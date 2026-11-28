# Width-eight tatami tilings by 2 × 3 rectangles

This is the complete research record for Mathar's Conjecture 24, equation (50) in arXiv:1311.6135. The independent geometric proof and the marked extension are in the English manuscript. Research and checks are dated 27 November 2026. This is an AI-generated manuscript without external peer review.

## Result

Let T_t(n) count grid tilings of the fixed 8 × n board by rotatable 2 × 3 rectangles, with exactly t interior four-tile meetings. For m ≥ 1,

    T_0(3m) = 1 + [3 divides m] + 2[4 divides m].

Area excludes other positive lengths. The empty board contributes once. Up to rectangle symmetries the positive-length count is 1 + [4 divides m]. For each fixed t ≥ 0 and r in {1,…,12}, T_t(3(12q+r)) is a polynomial of degree exactly t in q for every integer q ≥ 0.

## Contents of the complete archive

| File or directory | Purpose |
|---|---|
| paper/tatami_width_eight.pdf | English research manuscript |
| paper/tatami_width_eight.tex | Self-contained LaTeX source with vector diagram, full proof, transfer table and references |
| reports/中文研究成果说明.pdf | Illustrated Chinese introduction and results |
| reports/原创性核查报告.pdf | Three-stage literature and priority review |
| reports/证明审查与验证报告.pdf | Chinese proof audit and computational tests |
| reports/*.tex | Sources for the three Chinese reports, including their shared preamble |
| records/candidates.md | Candidate shortlist, exclusions and source status |
| records/literature.md | Human-readable literature ledger and scope limits |
| records/search*.json* | Query groups and web sources. Some direct or unsuccessful requests have no indexed hit list |
| records/proof-development.md | Derivation, dead ends, geometric classification and marked transfer |
| records/progress.md | Checkpoint history, final status and possible follow-up |
| paper/draft-notes.md | Earlier manuscript outline |
| code/ | All mathematical verification code |
| data/ | Raw board histograms, exact profiles, symbolic coefficients and verification report |
| SHA256SUMS | Checksums of every other archived file |

The separate code-and-data download contains code/, data/, the manuscript source (read by the verifier itself), this README and its own checksum list. Run the commands below from the top-level directory of either unpacked archive.

## Reproduce

Tested under Linux x86_64 with Python 3.12.14, SymPy 1.14.0 and g++ 14.2.0 (C++20). There are no random inputs. SymPy can be installed with the first command when required.

    python3 -m pip install sympy==1.14.0
    python3 code/verify.py --rebuild-direct

The second command compiles the C++ program in a temporary directory, regenerates the whole-board data and repeats all checks. Run the following to verify the stored histograms without compiling.

    python3 code/verify.py

A successful run returns status PASS in data/verification.json. Mismatches raise exceptions even when Python assertions are disabled.

The one-file English source can be compiled with XeLaTeX twice from paper/:

    xelatex -halt-on-error tatami_width_eight.tex
    xelatex -halt-on-error tatami_width_eight.tex

Use a TeX Live installation with the standard geometry, AMS, booktabs, TikZ/PGF, fontspec, unicode-math, fancyhdr and hyperref packages and Latin Modern OpenType fonts. The diagram is drawn inside the TeX file. To rebuild a Chinese report, run XeLaTeX twice from reports/ on result_zh.tex, originality_audit_zh.tex or proof_audit_zh.tex. These sources also use titlesec, Noto Serif CJK SC and Noto Sans CJK SC.

## Data guide

- direct_full.jsonl has one object per integer length 0–48. Entry t of histogram counts tilings with exactly t meetings. Omitted trailing coefficients are zero. tatami_orbits counts zero-meeting tilings after rectangle symmetries are identified. cell_checks counts completed tilings that also underwent a four-adjacent-cell-label scan.
- direct_two_defects.jsonl covers 0–90 with t ≤ 2. direct_tatami.jsonl covers 0–180 with t=0. These runs overlap the full enumeration.
- mathar_table51_extract.csv transcribes the 15 positive tileable lengths in the original Table 51, with totals and the first three defect columns. All other generated data are computed here.
- fixed_defects.csv gives t=0,…,6 at lengths 0,3,…,900 from the transfer. Whole-board enumeration has the separate limits above.
- transfer_certificate.json gives the seven-state weighted matrix, boundary vectors, twelve-step first derivative, two oriented zero-cost cycles and determinant coefficients for the full bivariate rational function. In polynomial strings x counts groups of three columns and u counts fourfold vertices. Python-style ** denotes exponentiation.
- verification.json records the mathematical and computational checks. The priority assessment is documented separately.

## Implementation design

profiles.py implements run-based column transitions. slab.py obtains every three-column row independently from placements and labelled cells with right overhang. exact_cover.cpp traverses whole-board tilings by their first empty cell and counts interior tile corners. manuscript_audit.py reads all 21 one-column rows and the 7 by 7 matrix from the delivered TeX and checks them against local geometry. verify.py performs symbolic and integer checks and writes the data.

The case n=36 can also be inspected directly:

    g++ -O3 -std=c++20 code/exact_cover.cpp -o exact_cover
    ./exact_cover 36 36 0

Its histogram starts with 4 and it reports 2 tatami symmetry classes. The whole-board search uses checked 64-bit histogram coefficients. Python uses arbitrary-precision integers.
