// Independent cell-based enumerator for an 8 by n board. C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <limits>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::uint64_t;
using Tile = std::array<int, 4>;  // left, bottom, width, height
constexpr int height = 8;
constexpr unsigned filled = (1u << height) - 1;

class Counter {
public:
    Counter(int n, int cap) : width(n), limit(cap), columns(n, 0),
        corners((n + 1) * (height + 1), 0) {}

    void run() {
        if ((width % 3) == 0) search(0, 0);
        std::cout << "{\"length\":" << width << ",\"histogram\":[";
        for (std::size_t i = 0; i < histogram.size(); ++i) {
            if (i) std::cout << ',';
            std::cout << histogram[i];
        }
        std::cout << "],\"tatami_orbits\":" << orbits.size()
                  << ",\"cell_checks\":" << cell_checks << "}\n";
    }

private:
    int width, limit;
    std::vector<unsigned> columns;
    std::vector<unsigned char> corners;
    std::vector<Tile> tiles;
    std::vector<Integer> histogram{0};
    std::set<std::vector<Tile>> orbits;
    std::uint64_t cell_checks = 0;

    // Standard rectangle group. The sole square of height 8 is untileable.
    void record_orbit() {
        std::vector<Tile> best;
        bool first = true;
        for (bool horizontal : {false, true}) {
            for (bool vertical : {false, true}) {
                std::vector<Tile> image;
                for (auto [x, y, w, h] : tiles)
                    image.push_back({horizontal ? width-x-w : x,
                                     vertical ? height-y-h : y, w, h});
                std::sort(image.begin(), image.end());
                if (first || image < best) best = image;
                first = false;
            }
        }
        orbits.insert(best);
    }

    // A separate local test reads the four incident cell labels on a finished board.
    int by_cell_labels() const {
        std::vector<int> labels(width * height, -1);
        for (std::size_t i = 0; i < tiles.size(); ++i) {
            auto [x, y, w, h] = tiles[i];
            for (int col = x; col < x+w; ++col)
                for (int row = y; row < y+h; ++row) labels[col*height+row] = static_cast<int>(i);
        }
        int count = 0;
        for (int col = 1; col < width; ++col) {
            for (int row = 1; row < height; ++row) {
                const int k = col*height + row;
                std::array<int,4> four{labels[k], labels[k-1],
                                        labels[k-height], labels[k-height-1]};
                std::sort(four.begin(), four.end());
                if (std::adjacent_find(four.begin(), four.end()) == four.end()) ++count;
            }
        }
        return count;
    }

    void search(int col, int defects) {
        while (col < width && columns[col] == filled) ++col;
        if (col == width) {
            if (width <= 18) {
                if (defects != by_cell_labels()) throw std::logic_error("vertex count mismatch");
                ++cell_checks;
            }
            if (defects == 0) record_orbit();
            if (histogram.size() <= static_cast<std::size_t>(defects)) histogram.resize(defects+1);
            if (histogram[defects] == std::numeric_limits<Integer>::max())
                throw std::overflow_error("histogram coefficient exceeds 64 bits");
            ++histogram[defects];
            return;
        }
        const int row = std::countr_zero(filled ^ columns[col]);
        for (int w : {2, 3}) {
            const int h = 5-w;
            if (col+w > width || row+h > height) continue;
            const unsigned mask = ((1u << h)-1) << row;
            bool free = true;
            for (int x = col; x < col+w; ++x) if (columns[x] & mask) free = false;
            if (!free) continue;

            std::array<int,4> vertex_ids;
            int used = 0, added = 0;
            for (int x : {col, col+w}) {
                for (int y : {row, row+h}) {
                    if (x == 0 || x == width || y == 0 || y == height) continue;
                    const int id = x*(height+1)+y;
                    vertex_ids[used++] = id;
                    if (++corners[id] == 4) ++added;
                }
            }
            if (limit < 0 || defects+added <= limit) {
                for (int x = col; x < col+w; ++x) columns[x] |= mask;
                tiles.push_back({col,row,w,h});
                search(col,defects+added);
                tiles.pop_back();
                for (int x = col; x < col+w; ++x) columns[x] ^= mask;
            }
            for (int v = 0; v < used; ++v) --corners[vertex_ids[v]];
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "Usage: exact_cover FIRST_LENGTH LAST_LENGTH MAX_DEFECTS (-1 for all)\n";
        return 2;
    }
    try {
        const int first = std::stoi(argv[1]), last = std::stoi(argv[2]), cap = std::stoi(argv[3]);
        if (first < 0 || last < first || cap < -1) throw std::invalid_argument("invalid range");
        for (int n = first; n <= last; ++n) Counter(n,cap).run();
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
