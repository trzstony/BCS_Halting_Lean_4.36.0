# Exact Reed–Solomon tensor-code corollary

The fixed-strategy endpoint is
`Papers.LowTotalDegree.Grid.reed_solomon_tensor_test`.
It assumes a finite field, a nonempty evaluation set of distinct elements,
(m>0), and (64mrle |J|). The local code is the set of evaluation
functions of polynomials of degree at most (r), and the decoder alphabet
is exactly the tensor submodule of locally legal tables.

The finite coefficient family (Z) represents the original mixed state,
with the right effects in the transpose convention. Any positive,
trace-one density matrix has this representation by
`Grid.grid_density_unit` and `Grid.grid_density_loss`; grouping effects
represents the corresponding equality checks. No purification or
enlargement of either player's spaces is used for the final projectors.
The common bound is (2^{155}m^9delta), with the same projectors for
both assignments of the roles and for whole-axis equality.

- `GridRSTwoGeometry`: exact (R_2=32) on the actual square via
  Polishchuk–Spielman, including arbitrary evaluation subsets.
- `GridCMSConditional`: nearest legal hyperplane cost with factor
  (12/	au^q) via the conflict graph and interpolation proof.
- `GridFourGroupRecurrence`: two hyperplane restrictions with total
  factor at most 169, then recursive robustness on the remaining
  original axes. The exact nested uniform law is separately checked.
- `GridDyadicRobustness`, `GridRSUniform`: the (R_1=1) case,
  dyadic recursion, and padding back down with the true retained-axis
  fraction, giving (R_mle32m^8).
- `GridJNVWYVerifierLaw`, `GridSubcubeExact`: the three-branch test
  of [JNVWY, arXiv:2111.08131v3](https://arxiv.org/html/2111.08131v3)
  Figures 1–2, with private role and reversal coins and the exact
  conditional product on a subcube. The maximal-subcube branch
  has the independent full-grid law, even at repeated points.
- `GridVerifierTransfer`: combines the same-state transfer,
  comparison reversal, and role budgets.

The build `lake build Papers.LowTotalDegree.GridReedSolomonVerifier
Papers.LowTotalDegree.GridSubcubeExact` uses the pinned Lean 4.36.0
toolchain. `BCSGridReedSolomonAxioms.lean` checks the proof route.
