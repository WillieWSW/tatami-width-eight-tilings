# Candidate register — 2026-11-27
The public sources and exact queries are indexed in search-log.json. Candidate selection used size of an exact proof, ease of testing hypotheses, and ability to separate proposed work from existing formulas.

| Source | Public problem and provenance | Decision |
|---|---|---|
| Erdős problem 1 | Distinct subset sums for n distinct integers in [1,N] imply N ≫ 2^n. Erdős dated it to 1931. The 2020 work of Dubroff–Fox–Xu gives an earlier lower bound. | Exclude. A subsequent cross-check found the September 2026 public disproof repository of T. Adamczewski, corroborated by MathWorld. We did not re-run that external Lean development. |
| OEIS A166482 | Nicolas Bělohoubek (2022), L-tetromino tilings of a 4 by 4n strip and a Fibonacci-binomial sum. | Exclude. Entry records a 2025 proof by Bělohoubek and Antonín Slavík. |
| Liang–Sagan, arXiv:2408.02782, revised Conjecture 8.8 | Liang and Sagan (2024, revised 2026). Each fixed column of unsigned Stirling numbers of the first kind crosses from log-concavity to log-convexity at a threshold. | Exclude. Shi-Mei Ma, ChinaXiv:202609.00184, claims a proof for a larger class; continued priority research here would be inappropriate. |
| Xie–Xu, arXiv:2408.09152v1, Conjecture 4.8 | Xie and Xu (2024). Rank-dependent additive matroid augmentation conjecturally implies three forms of log-concavity. | Exclude. Alex Chengyu Li's September 2026 preprint gives a counterexample even to ordinary log-concavity. |
| OEIS A232622; Mathar (2013), Conjecture 6 | Generating function of congruence classes of domino tilings of a 3 by 2n strip. | Reserve only. Classical symmetry enumeration creates a significant independent-priority question. |
| Mathar (2013), Conjecture 23 | Unrestricted width-eight tilings by rotatable 2 by 3 rectangles. | Exclude as a proposed new result. Mathar (2014) already computes the unmarked transfer function. |
| Mathar (2013), Conjecture 24, equation (50), Table 51 | Count individual grid tilings of an 8 by n rectangle by 2 by 3 tiles in either orientation, with no interior four-corner meeting. | Selected for precise prior-art checks and an all-length proof. The 2014 unrestricted series does not retain intersections. |

The Erdős status update is a concrete example of index lag. The initially surfaced earlier history page described an open problem. The newer public record is https://github.com/tadamcz/erdos1/blob/4b1b079aca49e7fea8ff47cc5a4e95af8285b168/README.md and https://mathworld.wolfram.com/ErdosDistinctSubsetSumsProblem.html . Sources for the other exclusions are indexed in literature.md.
