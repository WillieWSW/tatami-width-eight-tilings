# Current status — 27 November 2026

Complete. Mathar's Conjecture 24 is proved for every length. The English manuscript gives a computer-independent geometric proof and a separate all-length marked-transfer derivation. The fixed-defect quasipolynomial theorem is proved in the manuscript. The paper and three Chinese reports are in the paper/ and reports/ directories. Code, data, the candidate register and literature logs are complete.

The entire verifier was run from source, including recompilation of the independent whole-board enumerator. It passed. A transcription check of the delivered TeX compares all 21 one-column rows and the full three-column matrix with independent local geometry. There are no outstanding proof steps for either main theorem. Open matters outside the stated results include independent expert review, possible undiscovered prior art and determination of the least quasiperiod as a function of positive t. This project did not submit or publicly post the manuscript.

If restarting, consult README.md, records/literature.md, paper/tatami_width_eight.tex and data/verification.json. The instructions in the README reproduce the checks. The paragraphs below preserve the earlier checkpoint states.


# Research checkpoint — 2026-11-27
Selection: Mathar, arXiv:1311.6135, Conjecture 24, numbered equation (50) in the original PDF, Table 51. Individual placements with the board fixed, both tile orientations; no internal four-tile meeting. Original source posted 24 November 2013.

Write x=z^3. The proposed ordinary generating function in the compressed variable is (1+2x+3x^2+4x^3+5x^4+4x^5+3x^6)/(1+x+x^2-x^4-x^5-x^6). Area forces 3|n. Empty board contributes once.

Initial route: each unit column is partitioned into intervals of heights 2 or 3. Carry the remaining horizontal widths of its tiles. At each vertical interface test all internal seams of newly tiled vacant runs against ending seams. Research questions: classify permitted indefinite evolutions and exact end states; compare with a direct geometric enumerator; investigate period and quantified behavior when fourfold meetings are allowed. Derivation and final audit pending at this checkpoint.

Discarded preliminary path: for Stirling columns, the ratio of two elementary symmetric functions suggested studying differences of adjacent ratios. The priority search found Ma's earlier proof, so this approach was discontinued. An analogous direct-sum idea for weak augmentation was also abandoned upon locating Li's prior example. No novelty claim for either.

Stage 2. Derived an all-length candidate proof using band profiles (code/profiles.py).
There are four first-column partitions, 33 reachable oriented profiles, and a single zero-cost successor from each. The two cycles of lengths 9 and 24 are exchanged with themselves by vertical reflection; in the outside seed pair, boundaries occur every 12 columns. For positive m, T0(8,3m)=1+[3 divides m]+2[4 divides m]. Rational equivalence to Conjecture 24 verified algebraically in SymPy.

After quotienting profiles by top-bottom reflection *for the transfer only*, seven states suffice on each third column. The cost-zero three-column matrix has a 3-cycle and a 4-cycle. If M(u) is the transfer matrix, M(0)^12=I; expansion of (I+(M(u)^12-I))^q gives exact fixed-defect quasipolynomials. Calculated the linear coefficient of M(u)^12. Multiplying it by the terminal indicator gives a strictly positive vector, implying exact degree t on every compressed residue for each t>=1. Still to do: verify seven-state table with an independent geometric algorithm, investigate phase/leading terms, and check related publications (including non-English equivalents).
