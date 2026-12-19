# Simultaneous low degree and five-prediction reduction checkpoint

Source: the section “Simultaneous low-degree testing and answer reduction” of the
December 17 `main.tex`. These declarations use Lean 4.36.0 and the pinned project
manifest. All declared bounds use the source constants and retain the original
density matrix and local spaces where specified.

| Manuscript step | Lean endpoint |
|---|---|
| Classical decoding for tuples, treating any component error as one error | `Tuple.classical_tuple` |
| Simultaneous total-degree lemma; all three comparisons, also with finite seeds | `Tuple.simultaneous_total_degree`, `Tuple.simultaneous_total_degree_seeded` |
| Equality to bounded univariate answer form | `Tuple.legal_tuple_iff_univariate` |
| Condition on nonzero labeled direction, then average it without exposing the checked point | `Tuple.topAvg_labeled`, `Tuple.rawAvg_labeled`, `Tuple.labeledLineLoss_eq` |
| Send the representative by a linear map at each fixed raw direction | `Tuple.firstPivot_nonzero`, `Tuple.representativeLinear`, `Tuple.representative_ker`, `Tuple.representative_eq_of_mem` |
| First step of simultaneous individual-degree corollary, with `18 K_{6R} m δ` for total degree | `Tuple.simultaneous_diagonal_total_degree` |
| Exact visible inputs of five predictions and budget for eight branches | `Tuple.predictionView`, `Tuple.eight_branch_budget` |
| Extract seedwise projective tuple measurements with error `16 K_{6R} δ` | `Tuple.five_prediction_line_extraction` |
| Three alternating comparisons, summed over the five predictions | `Tuple.prediction_chain`, `Tuple.five_prediction_chain` |
| Hidden variables: original polynomial to coefficient budget, exact evaluation, root estimate, same-state bad-outcome mass bound | `Tuple.split_degree_budget`, `Tuple.split_eval`, `Tuple.hidden_prediction_actual`, `Tuple.quantum_prediction_mass` |
| Final rejection arithmetic, when the upstream estimates are supplied | `Tuple.prediction_rejection_constant` |

The axis bad-mass operator estimate and relabeling for the full individual-degree
corollary are still open. The answer-reduction corollary also still needs the
circuit, identity/certificate and verifier/completeness construction, composition
of the five bad-mass bounds into its decoder, and the cross-seed resampling and
final strategy transfer. The checked arithmetic is not a proof of those steps.

To verify:
```sh
lake build Papers.LowTotalDegree.TupleSeedExtraction \
  Papers.LowTotalDegree.TupleLineCoordinates Papers.LowTotalDegree.TupleDiagonalSlice \
  Papers.LowTotalDegree.TuplePredictionMass Papers.LowTotalDegree.TuplePredictionChain
lake env lean Verification/TupleAppendixAxioms.lean
```
