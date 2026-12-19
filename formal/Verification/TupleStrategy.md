# Answer reduction details, second checkpoint

This extends `TupleAppendix.md`, still using the December 17 `main.tex` and
Lean 4.36.0 with the pinned manifest.

- `TupleBooleanCertificate`, `TupleCircuitPolynomial`, `TupleAcceptance`:
  construct the product of gate-check interpolants (degree at most `3s+1`),
  construct the actual degree-bounded Boolean cube certificate, derive
  satisfaction from an identity with block-only polynomials, and detect false
  identities at half the points.
- `TupleArrayDecoder`, `TupleDecodeComposition`: read the two arrays by setting
  outside variables to zero, evaluate on the Boolean cube, round non-Boolean
  field entries to zero, and use the fixed injective encoding inverse (with a
  default off its range). Valid identities and block support imply acceptance
  under the source's circuit hypothesis. The identity-failure mass is at most
  twice the pointwise error plus twice the point comparison error; the checked
  event composition gives the manuscript's true-seed `γ` from the three masses.
- `TupleOutsideUnion`: proof of the five-component quantum bad-mass bound using
  one common state and tuple outcome, allowing distinct coordinate splits for
  each component.
- `TuplePerfectCompleteness`: commuting local projectors give an exact joint
  projective measurement. Its outcome probabilities are the original pair
  probabilities, it remains consistent, readouts of it stay consistent and
  commute, and either single-answer readout uses the corresponding original
  measurement.
- `TupleRejectionTransfer`, `TuplePrivateSeeds`, `TupleSeedVariance`,
  `TupleFinalTransfer`: the final predicate perturbation estimate under
  one-party replacement, exact independent local seed mixtures, the finite
  iid variance inequality and numerical cross-seed bound, and the actual
  local POVM construction on the unchanged state conditional on the averaged
  cross-seed energy estimates.

The named top-level answer-reduction corollary is not yet complete: in
particular the actual tuple outcomes and address split models still have to
be assembled with the conditional cross-seed Hilbert-space comparisons, then
integrated into the full verifier (including its algorithmic size and time
bounds). The axis relabeling part of the separate simultaneous individual-degree
corollary is still open.

Targeted build:
```sh
lake build Papers.LowTotalDegree.TupleArrayDecoder \
  Papers.LowTotalDegree.TupleOutsideUnion Papers.LowTotalDegree.TuplePerfectCompleteness \
  Papers.LowTotalDegree.TupleFinalTransfer Papers.LowTotalDegree.TupleSeedVariance
lake env lean Verification/TupleStrategyAxioms.lean
```
