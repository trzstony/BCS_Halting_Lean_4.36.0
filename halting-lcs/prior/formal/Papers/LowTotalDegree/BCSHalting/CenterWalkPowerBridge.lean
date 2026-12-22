module
public import Papers.LowTotalDegree.BCSHalting.CenterWalkCompression
public import Papers.LowTotalDegree.BCSHalting.ALTSmoothingBounds
import Mathlib.Tactic

/-! Uniform compression error for all bounded real coefficients is paid
only once per walk step. At each fixed power, this identifies the center
walk in the quotient with the actual lazy conjugation. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterWalkPowerBridge
open Filter Matrix Finset CenterSignRounding CenterMarkovNormalized
open CenterWalkSmoothing CenterWalkCompression ALTMatrixSmoothing ALTSmoothingBounds
open scoped BigOperators Topology Matrix.Norms.Frobenius

variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S] [Nonempty S] [Nonempty n]
local notation "M" => Matrix n n ℂ
variable (A : Atoms J n) (U : S → unitary M)

theorem norm_transfer (A : Atoms J n) (U : S → unitary M) (e : ℝ)
    (he : ∀ f : J → ℝ, (∀ j, |f j| ≤ 1) →
    ‖center A (transition U (form A f)) - transition U (form A f)‖ ≤ e)
    (k : ℕ) (f : J → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    ‖form A ((walk A U ^ k) f) - (transition U ^ k) (form A f)‖ ≤ (k : ℝ) * e := by
  induction k with
  | zero => simp
  | succ k ih =>
      let a := (walk A U ^ k) f
      let b := (transition U ^ k) (form A f)
      let X := transition U (form A a)
      let Y := transition U b
      have hEq : form A ((walk A U ^ (k + 1)) f) = center A X := by
        rw [pow_succ']
        exact walk_compression A U a
      have he1 : ‖center A X - X‖ ≤ e :=
        he a (walk_pow_preserves_bound A U k f hf)
      have he2 : ‖X - Y‖ ≤ (k : ℝ) * e := by
        change ‖transition U (form A a) - transition U b‖ ≤ _
        rw [← map_sub]
        exact (transition_norm_le U _).trans ih
      have hsplit : center A X - Y = (center A X - X) + (X - Y) := by abel
      rw [hEq, pow_succ']
      change ‖center A X - Y‖ ≤ _
      rw [hsplit]
      exact ((norm_add_le _ _).trans (add_le_add he1 he2)).trans_eq (by push_cast; ring)

omit [Nonempty n] in
theorem difference_norm (X Y : M) :
    ‖center A X - center A Y‖ ≤ ‖X - Y‖ := by
  rw [center_sub]
  exact center_trace_norm_le A _

end Papers.LowTotalDegree.BCSHalting.CenterWalkPowerBridge
