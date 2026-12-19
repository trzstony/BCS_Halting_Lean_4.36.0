# Reed–Solomon appendix, checkpoint 72

The fixed-strategy quantum transfer proposition and reversed comparisons
remain independently verified from checkpoint 71. The classical input
has advanced in this checkpoint:

- `GridRSRobustBase`: exact robustness ratio 1 in one dimension.
- `GridRSRestriction` and `GridRSInterpolate`: injective puncturing at
  the exact cardinality threshold, uniqueness when one box coordinate is
  enlarged, and a linear extension preserving every other restricted
  axis. These are the algebraic steps needed for CMS interpolation.
- `CslibPolishchukSpielman`: backport of the full arbitrary-field
  bivariate agreement and joint disagreement proofs from the newer Cslib
  Frontier commit. The project and its original dependency pins are
  unchanged. Provenance and Apache-2.0 license are in the matching
  `ThirdParty` directory.
- `GridRSPairBound`: exact arbitrary-evaluation Reed–Solomon agreement
  cardinality and the manuscript's factor-two joint point discrepancy
  bound in the high-agreement case. The error locator budget is the integer
  floor square root of the mismatch count, and both required strict
  inequalities follow under the manuscript's (128rle n) dimension-two
  condition and mismatch fraction less than 1/16.
- `GridRSBivariate`, `GridRSRobustTwo`: interpret those counts on the
  original typed square, take best rows and columns, and prove the exact
  robustness ratio 32 on the uniform product square.

Still open: instantiate the general CMS hyperplane bound by its actual
inconsistency graph, complete the grouping and power-of-two padding
geometry, and assemble the final polynomial Reed–Solomon corollary.
