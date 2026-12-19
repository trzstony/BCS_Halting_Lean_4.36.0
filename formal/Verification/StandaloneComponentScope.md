# December 17 manuscript: standalone ergodic component

`Papers.LowTotalDegree.BCSHalting.PrecisionStandaloneComponentExistence.exists_component`
is the literal data-returning interface for `lem:component` inside the countersequence proof. The
inputs are an actual compiled countersequence and an ultrafilter along which the tested precision
tends to infinity. No given internality model, selected corner, center, polars, or sign tuple is a
premise of this endpoint. The cut comes from the same weighted selection as the existing
contradiction; the proof does not use that contradiction.

The returned `PrecisionStandaloneComponent.Data` has the following fields.

- The matrix dimensions are positive. The finite centers are unital complex subalgebras which
  are commutative and closed under adjoint. Their bounded-sequence image in the normalized
  tracial quotient is exactly the center of the selected corner's relative H commutant.
- The exact elementary germ action preserves the whole complex center. There is one
  word-independent coordinate reader for the actual tested matrix labels; its value on
  every tested token is the selected polar. Each root uses that reader for **any**
  representative of its coefficient germ. The four input roots are trivial.
- The action of the full constant elementary subgroup is ergodic, in the sense that
  every invariant central element is a complex scalar. If a central element is fixed
  by the constant first-column stabilizer then it is fixed by the whole germ
  first-column stabilizer, including every off-first-column root.
- The original selected signs are central involutions. Their literal binary product family
  is equivariant for every binary special linear matrix and every binary column.
  The first sign is fixed by the constant first-column group, and the marked root times
  the second sign gives the stipulated nontrivial detector. The manuscript’s one-based
  distinguished positions are native indices 0 and 1.

`PrecisionSelectedComponentRead.read_by_token` gives the exact match for every coordinate
token; `root_any_coefficients` uses equality of coordinate representatives on an ultrafilter-large
set. `PrecisionSelectedComponentAvailability.roots_eventually_tested`
checks that these roots lie in the actual tested carrier on an
ultrafilter-large set. `TracialSelectedBinaryEquivariance.binaryWord_eq_prod` expands the sign family into the
literal finite product; `TracialCenterCodeSeparation.signElement_self` gives the involution
identity from the sign-group type. See [the interface map](LemComponentInterface.md) for a
field-by-field source trace.

Native target from the formal project:

```sh
LEAN_NUM_THREADS=1 lake build +Papers.LowTotalDegree.BCSHalting.PrecisionStandaloneComponentExistence
LEAN_NUM_THREADS=1 lake env lean Verification/StandaloneComponentAxioms.lean
LEAN_NUM_THREADS=1 lake env lean Verification/ComponentAlgebraAxioms.lean
```

The target does not change or replace the prior fixed-cutoff route. Separate appendix
weak-operator/von Neumann-algebra fidelity is not inferred from this finite-coordinate export.
