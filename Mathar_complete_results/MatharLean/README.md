# Width-eight rectangular tatami tilings

Lean 4.19.0 and Mathlib at the commit pinned in lakefile.toml. All transitive revisions are in lake-manifest.json. Install elan and use a network connection to fetch these exact public dependencies on the first build. From the directory containing this file:

```sh
lake exe cache get
lake build
lake env lean -t 0 Audit.lean
```

The default target imports every mathematical module. Audit.lean prints foundation dependencies. A build from an empty project build directory, reusing the pinned dependency cache, is recorded in verification/08-clean-build.log. Inspect individual propositions in their source modules. From the extracted project directory, use `sha256sum -c SHA256SUMS` to verify packaged file contents.

## Proof route

Geometry and Layout describe unit squares and brick placements. Equivalence and Corners prove the translations between representations. Columns exhausts the possible full columns. Orbits proves forced local continuation; Count uses it for arbitrary lengths; Series gives the rational identity. Routes, Paths and Dynamics count local meetings with multiplicity. Blocks, Leading and Quasipolynomial give the exact degree in each residue class. Weighted identifies the seven quotient rows including their multiplicities. Bivariate constructs the matrix resolvent. Specializations certifies the two scalar rational functions by uniqueness of formal-series recurrences. See docs for the mathematical correspondence and verification scope.
