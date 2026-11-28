# Provenance and literature log
Cutoff: 2026-11-27. The claim under review is an exact proof for all lengths of the zero-meeting width-eight model in Richard J. Mathar's Conjecture 24. Publication priority and correctness are assessed separately.

## Round 1 — problem selection
The first-pass command ledger is search-log.json (32 grouped requests). It includes the arXiv preprint and journal searches, Erdős Problems, OEIS and MathOverflow. Local papers were not supplied by the requester. See candidates.md for the shortlist and decisions. search-1-supplement.jsonl records subsequent source verification. Some earlier index dates predate the new papers cited below.

- **Primary target.** R. J. Mathar, *Paving Rectangular Regions with Rectangular Tiles: Tatami and Non-Tatami Tilings*, arXiv:1311.6135, submitted 24 Nov 2013. The target is Conjecture 24, Eq. (50), below Table 51 on printed page 34. Sections 1.1–1.2 distinguish fixed tilings, barred symmetry classes, and absolute board length. Printed Table 58 gives orbit data, a different statistic. Original publication https://arxiv.org/abs/1311.6135 and target https://arxiv.org/pdf/1311.6135#page=34 .
- Mathar's Conjecture 23 is unmarked. His 2014 approach evaluates exactly that series at width eight, using a tile counter (four tiles per three columns) in Eq. (34). Full text https://arxiv.org/pdf/1406.7788#page=12 . OEIS A236583 uses the compressed length already: https://oeis.org/A236583 .
- Original Stirling question and later proof claim: https://arxiv.org/pdf/2408.02782 and https://chinarxiv.org/items/chinaxiv-202609.00184 . The source paper has versions with different numbering. The current preprint has Conjecture 8.8 for this problem.
- Xie–Xu preprint, Conjecture 4.8, and earlier counterexample at the cutoff: https://arxiv.org/html/2408.09152v1 and https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7434141 . Distinguish their rank-dependent assertion from the different additive 2-matroid assertion in Conjecture 4.4.
- L-tetromino interpretation originally proposed in 2022 and already settled: https://oeis.org/A166482 and https://msekce.karlin.mff.cuni.cz/~slavik/papers/L-tetromino-tilings.pdf .
- No. 1 distinct subset sums: contemporary source of 1931 date https://www.erdosproblems.com/history/1 ; lower bound https://arxiv.org/abs/2006.12988 ; public disproof and updated cross-reference https://github.com/tadamcz/erdos1/blob/4b1b079aca49e7fea8ff47cc5a4e95af8285b168/README.md and https://mathworld.wolfram.com/ErdosDistinctSubsetSumsProblem.html . Its formalization has not been executed by this study.
- Conjecture 6 on congruence classes of ordinary domino tilings: https://oeis.org/A232622 and https://arxiv.org/pdf/1311.6135#page=9 . Considered as a reserve, never asserted to be new.
- MathOverflow was used for candidate discovery, including https://mathoverflow.net/questions/258386/ ; its domino determinant concerns a different tile.

## Round 2 — checking the proof route
After finding a deterministic zero-cost transfer, targeted public-index and full-text queries used the actual tile, widths, constraint, and newly identified structural description. Representative original queries follow. The later repetition of the key method searches is in search-2-recheck.jsonl.

| Query or object examined | Closest hit | Resolution |
|---|---|---|
| “tatami” “hexominoes” 2 × 3 rectangular tilings 8 rows width-eight no four corners | Mathar 2013, tables 51 and 58 | A conjecture and data appear at the primary source. |
| 2x3 tatami tilings 8 x 3n equals 1 plus divisible by 3 and 4 Mathar Conjecture 24 Eq (50) | OEIS A236583 and 2014 Eq. (34) | Same board and tile, all intersection counts summed. Already at length six the total is 4 while the zero-meeting count is 1. |
| OEIS 2 X 3 rectangular tiles 8 X 3n and the period 1,1,2,3,1,2,1,3,2,1,1,4 | A192094 and other fixed-height sequences | A192094 uses small monomers and dimers, different tiles. A numerical sequence, if matched without the tiling correspondence, does not supply a proof here. |
| tilings fixed number of four corners meet quasipolynomial rectangular tiles / near-tatami | Ruskey–Woodcock; Erickson et al. | The underlying tile sets differ. A single planar axis scaling cannot turn both orientations of their domino into the two orientations of our tile. |
| rectangular tiling no cross junctions / fault-free / four-way joints | General polyomino accounts and fixed-height straight-bar results | A full fault line is different from a single four-corner meeting. The strip proof here uses complete cuts to classify the local rule. |
| “Bivariate Generating Functions Enumerating Non-Bonding Dominoes” | Mathar 2024 | Disjoint non-edge-sharing domino placements, different shape and constraint. |
| incongruent tatami tilings 8 x (3n), Table 58, Mathar only one two every fourth | Table 58, not a retrieved all-length proof | Reflected orientations are distinguished in the main count. The orbit theorem is a separate consequence. |
| sources citing the 2013 title and 2014 transfer work | https://code-spot.co.za/downloads/polyominoes/Polyominoes.pdf | The bibliography identifies both works. An exhaustive forward traversal was unavailable. No novelty inference was made from this item alone. |

Relevant primary publications:
- F. Ruskey and J. Woodcock, *Counting Fixed-Height Tatami Tilings*, Electron. J. Combin. 16 (2009), R126. https://doi.org/10.37236/215
- A. Erickson, F. Ruskey, J. Woodcock and M. Schurch, *Monomer-Dimer Tatami Tilings of Rectangular Regions*, Electron. J. Combin. 18 (2011), P109. https://doi.org/10.37236/596
- R. J. Mathar, *Bivariate Generating Functions Enumerating Non-Bonding Dominoes on Rectangular Boards*, arXiv:2404.18806. https://arxiv.org/abs/2404.18806
- M. Aggarwal and S. Ram, *Generating functions for straight polyomino tilings of narrow rectangles*, https://arxiv.org/abs/2206.04437 ; M. Aggarwal, H. Koley and S. Ram, *Straight polyomino tilings of rectangles and special rim-hook tableaux*, https://arxiv.org/abs/2604.21852 . Both use straight bars rather than rotatable 2 by 3 hexominoes.
- OEIS A192094 https://oeis.org/A192094 is a different eight-row model.

## Round 3 — post-proof challenge
search-3.jsonl records the post-proof queries, with original request objects and index result URLs where provided. Queries used exact problem labels, the coefficients/period, alternative junction terminology, weighted rational functions, near-tatami counts, a 2024–2026 preprint window, and Chinese, Japanese, French, German and English formulations. Targeted searches included repository/gray literature domains. In particular, a Zenodo item for Mathar's unrelated A026771 lag-eight recurrence was returned: the “eight” is a recurrence order and the OEIS problem has a different definition. We cross-checked the nearest genuinely related theorem, 2014 Eq. (34), by deducing its rational expression from the marked matrix at u=1, and the original proposal at u=0.

Limits: Direct Semantic Scholar and OpenAlex citation endpoints and an ADS citation page did not return usable results. A survey PDF was accessible in one retrieval and a later within-document request encountered a size limit. No complete forward-citation graph or subscription-index certificate is claimed. Search summaries were discovery aids. Substantive comparisons used original papers, author pages or OEIS entries. The command ledgers record search hits, not a claim that every returned paper was fully reviewed.

## Attribution decision
The numerical sequence, its conjectured generating function, and its original positive-length samples are due to Mathar. Transfer matrices and their formal series, the matrix binomial identity, and general finite-state counting are established techniques. The independently derived contributions here are the forced-piece proof for Conjecture 24, its orbit consequence, the junction-marked special transfer, and the exact degree on each residue class for every fixed t. No prior proof of these specific results was identified within the search scope. This describes the evidence for priority and leaves open the possibility of earlier material outside that scope.
