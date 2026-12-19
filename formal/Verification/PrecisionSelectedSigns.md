# Selected component: fixed sign identities

This formalizes the fixed-sign portion of “Selecting the component” in
revised main.tex, on the actual compiler lists.

- `PrecisionSelectedDetector.detecting_mean` obtains the ambient weighted
  lower bound from the counterexample's marked-word separation.
  `detect_measured` uses the exact rank normalization on each corner.
- `CornerSelectedCovariance.covariance_selected` transfers one exact ambient
  conjugation identity by a projected squared residual and two replacements
  by corner polar unitaries. `restricted_one` and `restricted_mul` transfer
  the products of the already supported signs without polar error.
- `PrecisionComponentSigns.exists_component_and_signs` pays for all the
  finitely many residuals together, and preserves the growing column-root
  slack, the four equation kills, expansion, detection, and an additional
  nonnegative cost with vanishing weighted mean.
- `PrecisionActualSignCovariance` supplies the concrete ambient identities
  for the binary roots, the fixed first-column generators, and the witness
  root. Its token membership is for the actual selected compiler lists,
  including the witness expression itself.

These statements start with the pointwise center-sign representatives and
their quotient equalities (or, for the abstract transfer statement, the
ambient quotient identities). They neither assume nor prove the abstract
group to be represented by an already-existing finite model.
