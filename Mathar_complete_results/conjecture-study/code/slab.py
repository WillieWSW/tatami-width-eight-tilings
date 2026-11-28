"""Enumerate three-column extensions geometrically, independently of profiles.py.

Each source word gives all rectangles intersecting column 0, including their
overhang. Fill the following columns with labelled rectangles, allow right
overhang, and read both the new word and fourfold meetings from cell labels.
"""
from collections import Counter

BANDS = {'a': (2, 1), 'b': (2, 2), 'c': (2, 3), 'd': (3, 1), 'e': (3, 2)}
LETTER = {band: name for name, band in BANDS.items()}
STATES = ('aaaa', 'abbb', 'accc', 'add', 'aee', 'dad', 'eae')
STARTS = ('cccc', 'cee', 'ece', 'eec')


def extensions(word, steps):
    if sum(BANDS[letter][0] for letter in word) != 8:
        raise ValueError('source must span height 8')
    height = 8
    cells = [[None for _ in range(height)] for _ in range(steps+3)]

    def mark(x, y, w, h, rect):
        for col in range(max(x, 0), x+w):
            for row in range(y, y+h):
                cells[col][row] = rect

    y = 0
    for letter in word:
        h, remaining = BANDS[letter]
        w = 5-h
        x = remaining-w
        mark(x, y, w, h, (x, y, w, h))
        y += h

    result = Counter()

    def visit():
        for col in range(1, steps+1):
            for row in range(height):
                if cells[col][row] is not None:
                    continue
                for w, h in ((2,3), (3,2)):
                    if row+h > height:
                        continue
                    if any(cells[i][j] is not None
                           for i in range(col, col+w) for j in range(row, row+h)):
                        continue
                    mark(col, row, w, h, (col, row, w, h))
                    visit()
                    mark(col, row, w, h, None)
                return
        end_word = []
        for y, (left, bottom, w, h) in enumerate(cells[steps]):
            if y == bottom:
                end_word.append(LETTER[h, left+w-steps])
        name = ''.join(end_word)
        defect = sum(len({cells[x-1][y-1], cells[x-1][y],
                          cells[x][y-1], cells[x][y]}) == 4
                     for x in range(1, steps+1) for y in range(1, height))
        result[min(name, name[::-1]), defect] += 1

    visit()
    return result
