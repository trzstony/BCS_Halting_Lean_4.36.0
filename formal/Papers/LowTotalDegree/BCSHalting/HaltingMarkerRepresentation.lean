module

public import Papers.LowTotalDegree.BCSHalting.BaseSlofstraForward
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-! Extend the regular finite representation by the new marked reflections.
A diagonal sign on the pairs of the distinguished fixed-point-free involution
implements exactly the same exchange of the two eigenspaces as in the manuscript. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingMarkerRepresentation

open Matrix Equiv Equiv.Perm BaseSlofstraForward

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def exchangeSign (p : Perm Q) (x : Q) : ℂ :=
  if (Fintype.equivFin Q x).val < (Fintype.equivFin Q (p x)).val then 1 else -1

def exchange (p : Perm Q) : Matrix Q Q ℂ := Matrix.diagonal (exchangeSign p)

omit [DecidableEq Q] in
private theorem star_exchangeSign (p : Perm Q) (x : Q) :
    star (exchangeSign p x) = exchangeSign p x := by
  unfold exchangeSign
  split <;> simp

omit [DecidableEq Q] in
private theorem square_exchangeSign (p : Perm Q) (x : Q) :
    exchangeSign p x * exchangeSign p x = 1 := by
  unfold exchangeSign
  split <;> norm_num

theorem exchange_reflects (p : Perm Q) : IsReflection (exchange p) := by
  constructor
  · change (Matrix.diagonal (exchangeSign p))ᴴ = Matrix.diagonal (exchangeSign p)
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    exact star_exchangeSign p x
  · rw [exchange, Matrix.diagonal_mul_diagonal]
    simp only [square_exchangeSign, Matrix.diagonal_one]

theorem perm_reflects (p : Perm Q) (hp : p * p = 1) : IsReflection (p.permMatrix ℂ) := by
  have hinv : p⁻¹ = p := inv_eq_of_mul_eq_one_right hp
  constructor
  · change (p.permMatrix ℂ)ᴴ = p.permMatrix ℂ
    rw [Matrix.conjTranspose_permMatrix, hinv]
  · rw [← Matrix.permMatrix_mul, hp, Matrix.permMatrix_one]

omit [DecidableEq Q] in
private theorem exchangeSign_mul (p : Perm Q) (hp : p * p = 1)
    (hf : ∀ x, p x ≠ x) (x : Q) :
    exchangeSign p x * exchangeSign p (p x) = -1 := by
  have hpp : p (p x) = x := congrArg (fun q : Perm Q => q x) hp
  have hne : (Fintype.equivFin Q x).val ≠ (Fintype.equivFin Q (p x)).val :=
    fun he => hf x ((Fintype.equivFin Q).injective (Fin.ext he)).symm
  rcases lt_or_gt_of_ne hne with h | h
  · simp [exchangeSign, hpp, h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · simp [exchangeSign, hpp, h, Nat.not_lt_of_ge (Nat.le_of_lt h)]

theorem exchange_conj (p : Perm Q) (hp : p * p = 1) (hf : ∀ x, p x ≠ x) :
    exchange p * p.permMatrix ℂ * exchange p = -(p.permMatrix ℂ) := by
  ext x y
  rw [exchange, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  by_cases h : p x = y
  · subst y
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply, exchangeSign_mul p hp hf]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply, h]

omit [Fintype Q] [DecidableEq Q] in
/-- The usual left regular permutation action, multiplicative in the group element. -/
def leftRegular [Group Q] : Q →* Perm Q where
  toFun := Equiv.mulLeft
  map_one' := Equiv.ext fun x => one_mul x
  map_mul' g h := Equiv.ext fun x => mul_assoc g h x

/-- The marker step supplies (j^{-}=-j) and an involution (t) satisfying
the signed two-variable equation (jj^{-}=-I) and (tjt=j^{-}). -/
theorem marker_extension [Group Q] (j : Q) (hj : j * j = 1) (hne : j ≠ 1) :
    let J := (leftRegular j).permMatrix ℂ
    ∃ T J' : Matrix Q Q ℂ, IsReflection J ∧ IsReflection T ∧ IsReflection J' ∧
      Commute J J' ∧ J * J' = -1 ∧ T * J * T = J' := by
  let p : Perm Q := leftRegular j
  have hp : p * p = 1 := by
    change leftRegular j * leftRegular j = 1
    rw [← map_mul, hj, map_one]
  have hf (x : Q) : p x ≠ x := by
    intro h
    have h' : j * x = 1 * x := h.trans (one_mul x).symm
    exact hne (mul_right_cancel h')
  let J := p.permMatrix ℂ
  have hJ : IsReflection J := perm_reflects p hp
  refine ⟨exchange p, -J, hJ, exchange_reflects p, ⟨?_, ?_⟩, ?_, ?_,
    exchange_conj p hp hf⟩
  · rw [star_neg, hJ.1]
  · rw [neg_mul_neg, hJ.2]
  · exact (Commute.refl J).neg_right
  · rw [mul_neg, hJ.2]

end Papers.LowTotalDegree.BCSHalting.HaltingMarkerRepresentation
