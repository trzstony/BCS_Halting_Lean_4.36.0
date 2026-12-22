module

public import Papers.LowTotalDegree.GridReplacement
public import Papers.LowTotalDegree.GridMaskMass
import Mathlib.Tactic

/-! Convert the off-diagonal Kraus defect to the actual mask of each
question-dependent axis dilation. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators ComplexOrder MatrixOrder

variable {T N H I A : Type*} [Fintype T] [Fintype N] [Fintype H] [Fintype I] [Fintype A]

/-- The one-point off-diagonal replacement in the exact form used by the
grid appendix: its cost is twice the root-mean-square Kraus lift error. -/
theorem axis_disagree_mask_bound [DecidableEq N] [DecidableEq A]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (label : T → H → A)
    (K : T → A → Matrix N N ℂ) (hK : ∀ t a, (K t a).IsHermitian)
    (hKsum : ∀ t, ∑ a, K t a * K t a = 1)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    √(∑ t, p t * ∑ i, rectSquare (disagreeMask (label t) (V t * W i * (V t)ᴴ))) ≤
      √(∑ t, p t * ∑ i, ∑ b, ∑ c, if b ≠ c then rectSquare (K t b * W i * K t c) else 0) +
      2 * √(∑ t, p t * ∑ a,
        rectSquare (localDilationError (V t) (symbolProjector (label t) a) (K t a) * X)) := by
  classical
  let E t a := symbolProjector (label t) a * V t
  let P t a := V t * K t a
  have hE t := projected_lift_gram (V t) (hV t) (symbolProjector (label t))
    (symbolProjector_hermitian (label t)) (symbolProjector_idempotent (label t))
    (symbolProjector_complete (label t))
  have hP t := kraus_lift_gram (V t) (hV t) (K t) (hK t) (hKsum t)
  have h := one_point_compare p hp P E hP hE W hX hl hr
  have he t i b c : E t b * W i * (E t c)ᴴ =
      symbolProjector (label t) b * (V t * W i * (V t)ᴴ) * symbolProjector (label t) c :=
    ideal_single_sandwich _ _ _ (symbolProjector_hermitian _ _) _
  have hp' t i b c : rectSquare (P t b * W i * (P t c)ᴴ) = rectSquare (K t b * W i * K t c) := by
    rw [show P t b = V t * K t b from rfl, show P t c = V t * K t c from rfl,
      original_kraus_sandwich _ (hV _), (hK _ _).eq]
  simp only [he, hp', ← disagreeMask_square_eq_sum] at h
  exact h

end Papers.LowTotalDegree.Grid
