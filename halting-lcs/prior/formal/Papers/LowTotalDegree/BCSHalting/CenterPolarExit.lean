module
public import Papers.LowTotalDegree.BCSHalting.CenterPolarFixed
import Mathlib.Tactic

/-! The same finite center-walk boundary controls, individually and uniformly
over its fixed finite generator list, the normalized polar error in a block.
This does not require the block to have ambient mass bounded away from zero. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterPolarExit
open Filter Matrix Finset CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized
open WeightedAlmostErgodic WeightedCutBoundary CenterPolarFixed
open CornerWordTransport PolarCornerBothSides
open scoped BigOperators Topology Matrix.Norms.Frobenius
variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Nonempty n] [Fintype S]
local notation "M" => Matrix n n ℂ

set_option maxHeartbeats 2000000 in
-- The Frobenius matrix norm and corner unitary have reducible wrappers.
theorem exists_polar_of_exit (A : Atoms J n) (U : S → unitary M) (B : J → Bool)
    (hB : 0 < (cutProj A B).trace.re) :
    ∃ V : S → CornerUnitary (cutProj A B), ∀ u,
      ‖(U u : M) * cutProj A B - (V u).val‖ / Real.sqrt (cutProj A B).trace.re ≤
        Real.sqrt (4 * (Fintype.card S : ℝ) * (boundary (w A U) B / cutMass (μ A) B)) := by
  let Q := cutProj A B
  let m := Q.trace.re
  let d : ℝ := Fintype.card n
  let a (u : S) : ℝ := ‖(U u : M) * Q - Q * (U u : M)‖ ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : 0 ≤ boundary (w A U) B := by
    unfold boundary
    exact sum_nonneg fun x _ => sum_nonneg fun j _ =>
      ite_nonneg (w_nonneg A U x j) le_rfl
  choose V hV _ using
    fun u => exists_both_errors (U u) Q (cutProj_hermitian A B) (cutProj_sq A B)
  refine ⟨V, ?_⟩
  intro u
  have hcard : (Fintype.card S : ℝ) ≠ 0 := by
    let _ : Nonempty S := ⟨u⟩
    positivity
  have hsum : (∑ v, a v) = 4 * (Fintype.card S : ℝ) * d * boundary (w A U) B := by
    have h := normalized_cut_commutator A U B
    rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div] at h
    change boundary (w A U) B = (∑ v, a v) / d / (Fintype.card S : ℝ) / 4 at h
    field_simp [hd.ne', hcard] at h
    linear_combination -h
  have hp : a u ≤ 4 * (Fintype.card S : ℝ) * d * boundary (w A U) B := by
    rw [← hsum]
    exact single_le_sum (f := a) (fun v _ => sq_nonneg _) (mem_univ u)
  change ‖(U u : M) * Q - (V u).val‖ / Real.sqrt m ≤ _
  refine (Real.le_sqrt (by positivity) (by
    exact mul_nonneg (by positivity) (div_nonneg hb (by
      rw [cutMass_normalized]; positivity)))).mpr ?_
  rw [div_pow, Real.sq_sqrt hB.le, cutMass_normalized]
  calc
    _ ≤ (4 * (Fintype.card S : ℝ) * d * boundary (w A U) B) / m :=
      div_le_div_of_nonneg_right ((hV u).trans hp) hB.le
    _ = _ := by
      change _ = _ * (boundary (w A U) B / (m / d))
      field_simp [hd.ne', show m ≠ 0 from hB.ne']

end Papers.LowTotalDegree.BCSHalting.CenterPolarExit
