# Original malformed replies in the simultaneous test

For the December 17 manuscript, Appendix `comp:simultaneous`, the earlier
`Tuple.simultaneous_individual_degree` covered legal coefficient wires.
The checked `Tuple.simultaneous_individual_degree_raw` now also compares
against the original submitted point answers, with failures to parse counted
as mismatches. All three comparisons use the unchanged state and use projective
decoded tuples on the original spaces. The constant remains
`(756 * sharpBlockConstant (6 * R) + 252) * m * δ`; the positive ambient
dimension is written `m + 1` in Lean.

* `TupleIndividualMalformedSampler` groups parse failures into `none` for each
  question type. The raw direction, label, point, and both type tags are
  unchanged. Both sides must parse in any tested comparison; the two
  axis/diagonal branches impose no comparison. The zero-direction branch
  retains the manuscript's singleton convention. Mapping parse failures to
  legal zero replies cannot increase rejection in any branch.
* `TupleIndividualRestoreBudget` keeps the typed pre-restoration losses
  `38e+216mδ`, `42e+216mδ+27δ`, and `e`, with `e=18K_(6R)mδ`.
* `TupleIndividualMalformed` charges each player's malformed point marginal
  at most `9δ` from the point-point comparison. It restores the original
  point replies and recovers the exact common constant.

A finite literal wire alphabet with a parser can be pushed to the option
alphabet by classical outcome grouping (`RecoveryDistance.prob_map`).
No particular variable-length binary parser implementation is asserted.
The separate necessity-of-dimension example is not part of this endpoint.

With the pinned project, run:
```sh
lake build Papers.LowTotalDegree.TupleIndividualMalformed
lake env lean Verification/BCSTupleMalformedAxioms.lean
```
