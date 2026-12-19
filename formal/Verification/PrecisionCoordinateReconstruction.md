# Coordinate reconstruction to one precision cutoff

`PrecisionCoordinateReconstruction.lean` is the instantiation of the
generic coordinate reconstruction interface needed in the revised
manuscript, Sections 5–6. It leaves production of the finite coordinate
rank models to the generic theorem.

- `CoordinateReconstruction` takes any nonempty finite tuple of actual
  coordinate unitary sequences, a free ultrafilter on the naturals,
  eventually positive dimensions, and a quantitative gap on the
  orthogonal complement of the completed conjugation fixed space.
- `RankDataModels` uses the same rank-model conclusion as
  `ALTCoordinateModelChoice.model_of_good_coordinates`. All the quotient
  classes use the original dimensions, and the model tests commutation
  with the images of the given tuple.
- `internal_of_rank_data` turns that exact model into the
  `HasInternalRankModel` of the actual original H subgroup commutant.
  It uses the checked equivalence between commutation with the measured
  H-generator tuple and commutation with the full H subgroup in the
  quotient.
- `ambient_of_coordinate_reconstruction` instantiates the generic
  theorem on the original counterexample sequence. It uses the finite
  measured H tuple and the checked `gap_indexed` bound, and checks all
  free-ultrafilter, positive-dimension, and gap-constant hypotheses.
  It neither changes coordinates nor assumes local corner data.
- `uniform_cutoff_of_coordinate_reconstruction` uses the resulting
  `AmbientReconstruction` in the verified countersequence
  contradiction. Only the generic reconstruction and the manuscript's
  numerical rank bound remain as inputs to this declaration.

Replay in the pinned Lean 4.36.0 project:

```sh
lake build Papers.LowTotalDegree.BCSHalting.PrecisionCoordinateReconstruction
lake env lean Verification/PrecisionCoordinateReconstructionAxioms.lean
```
