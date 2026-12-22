module
public import Papers.LowTotalDegree.BCSHalting.CornerTraceScaling
public import Papers.LowTotalDegree.BCSHalting.CornerWordTransport
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! A supported ambient corner unitary becomes a genuine unitary in
its coordinate matrix algebra. Products and adjoints are transported
exactly, including arbitrary short word evaluations. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CoordinateCornerUnitary
open Matrix CornerTraceScaling CornerWordTransport SlofstraSixRows
open scoped Matrix.Norms.Frobenius
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable (b : n → Bool)

abbrev Support := {i : n // b i = true}

omit [Fintype n] in
theorem reduced_coordProj : reduced b (coordProj b) = 1 := by
  ext i j
  simp [reduced, coordProj, diagonal_apply, Matrix.one_apply, i.prop, Subtype.ext_iff]

omit [Fintype n] [DecidableEq n] in
theorem reduced_adjoint (X : M) : reduced b Xᴴ = (reduced b X)ᴴ := rfl

theorem reduced_mul (X Y : M) (hX : X * coordProj b = X) :
    reduced b (X * Y) = reduced b X * reduced b Y := by
  classical
  ext i j
  simp only [reduced, submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k : n => b k = true))
    (by simp) (fun k => X i k * Y k j), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : b k = true
  · simp [hk]
  · have hz := congrArg (fun Z : M => Z i k) hX
    change (X * coordProj b) i k = X i k at hz
    rw [coordProj, mul_diagonal, ite_eq_right hk, mul_zero] at hz
    simp [hk, ← hz]

def reducedUnitary (V : CornerUnitary (coordProj b)) : unitary (Matrix (Support b) (Support b) ℂ) :=
  ⟨reduced b V.val, by
    constructor
    · change (reduced b V.val)ᴴ * reduced b V.val = 1
      have h := congrArg Matrix.conjTranspose V.left
      have hq : (coordProj b)ᴴ = coordProj b := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp [coordProj, conjTranspose_apply]
        · simp [coordProj, conjTranspose_apply, hij, Ne.symm hij]
      simp only [conjTranspose_mul, hq] at h
      rw [← reduced_adjoint, ← reduced_mul b _ _ h, V.gram, reduced_coordProj]
    · change reduced b V.val * (reduced b V.val)ᴴ = 1
      rw [← reduced_adjoint, ← reduced_mul b _ _ V.right, V.cogram, reduced_coordProj]⟩

theorem unitary_mul (V W : CornerUnitary (coordProj b)) :
    reducedUnitary b (product V W) = reducedUnitary b V * reducedUnitary b W := by
  apply Subtype.ext
  exact reduced_mul b _ _ V.right

noncomputable def resize (V : CornerUnitary (coordProj b)) :
    unitary (Matrix (Fin (Fintype.card (Support b))) (Fin (Fintype.card (Support b))) ℂ) := by
  let E := Matrix.reindexStarAlgEquiv ℂ ℂ (Fintype.equivFin (Support b))
  exact Unitary.map (show _ →⋆* _ from ⟨E.toMonoidHom, map_star E⟩) (reducedUnitary b V)

theorem resize_val (V : CornerUnitary (coordProj b)) :
    (resize b V).val =
      Matrix.reindex (Fintype.equivFin (Support b)) (Fintype.equivFin (Support b))
        (reduced b V.val) :=
  rfl

theorem resize_mul (V W : CornerUnitary (coordProj b)) :
    resize b (product V W) = resize b V * resize b W := by
  rw [resize, unitary_mul, map_mul]
  rfl

theorem reindex_frobenius_sq {p s : Type} [Fintype p] [Fintype s] [DecidableEq p] [DecidableEq s]
    (e : p ≃ s) (X : Matrix p p ℂ) :
    ‖Matrix.reindex e e X‖ ^ 2 = ‖X‖ ^ 2 := by
  simp only [frobenius_sq, Matrix.reindex_apply, Matrix.submatrix_apply]
  calc
    (∑ i : s, ∑ j : s, ‖X (e.symm i) (e.symm j)‖ ^ 2) =
        ∑ i : s, ∑ j : p, ‖X (e.symm i) j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => Equiv.sum_comp e.symm (fun j => ‖X (e.symm i) j‖ ^ 2)
    _ = _ := Equiv.sum_comp e.symm (fun i => ∑ j : p, ‖X i j‖ ^ 2)

set_option maxHeartbeats 600000 in
-- The reindexed Frobenius norms see two equivalent finite index types.
theorem mass_mul_distance (V W : CornerUnitary (coordProj b)) [Nonempty (Support b)] :
    (coordProj b).trace.re / (Fintype.card n : ℝ) * hsDistance (resize b V) (resize b W) ^ 2 =
      ‖V.val - W.val‖ ^ 2 / (Fintype.card n : ℝ) := by
  have hl : coordProj b * (V.val - W.val) = V.val - W.val := by
    rw [Matrix.mul_sub, V.left, W.left]
  have hr : (V.val - W.val) * coordProj b = V.val - W.val := by
    rw [Matrix.sub_mul, V.right, W.right]
  have hd : 0 ≤ (Fintype.card (Support b) : ℝ) := Nat.cast_nonneg _
  have hn :
      ‖(resize b V).val - (resize b W).val‖ ^ 2 = ‖reduced b (V.val - W.val)‖ ^ 2 := by
    rw [resize_val, resize_val]
    let e := Fintype.equivFin (Support b)
    have hSub : Matrix.reindex e e (reduced b V.val) - Matrix.reindex e e (reduced b W.val) =
        Matrix.reindex e e (reduced b (V.val - W.val)) := rfl
    rw [hSub]
    exact reindex_frobenius_sq e _
  rw [hsDistance, div_pow, Fintype.card_fin, Real.sq_sqrt hd, hn]
  exact (normalized_reduced_eq b _ hl hr).symm

end Papers.LowTotalDegree.BCSHalting.CoordinateCornerUnitary
