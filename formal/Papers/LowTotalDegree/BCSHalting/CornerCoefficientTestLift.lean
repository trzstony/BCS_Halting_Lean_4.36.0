module

public import Papers.LowTotalDegree.BCSHalting.CornerCoordinateMatrix
public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnLocal
public import Papers.LowTotalDegree.BCSHalting.CenterSignRounding
import Mathlib.Tactic

/-! An arbitrary real coefficient-box contraction in rank coordinates
lifts, by zero extension, to a supported local SOS test. No relation
between its atoms and the ambient relative commutant is required. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CornerCoefficientTestLift

open Matrix CornerBasisTransfer CornerCoordinateMatrix CornerTraceScaling CoordinateCornerUnitary
open CenterSignRounding PrecisionColumnLocal
open scoped ComplexOrder

variable {m : Type} [Fintype m] [DecidableEq m]
variable {Q : Matrix m m ℂ} (B : CornerCoordinates Q)

local notation "D" => Fin (rank B)
local notation "M" => Matrix m m ℂ
local notation "N" => Matrix D D ℂ

def idx (p : D) : m := ((Fintype.equivFin (Support B.mask)).symm p).val

theorem idx_injective : Function.Injective (idx B) :=
  Subtype.val_injective.comp (Fintype.equivFin (Support B.mask)).symm.injective

def insertion : Matrix m D ℂ := fun i p => if i = idx B p then 1 else 0

theorem insertion_adjoint_apply (p : D) (i : m) :
    (insertion B)ᴴ p i = if i = idx B p then 1 else 0 := by
  by_cases h : i = idx B p <;> simp [conjTranspose_apply, insertion, h]

theorem insertion_gram : (insertion B)ᴴ * insertion B = 1 := by
  ext p q
  simp only [Matrix.mul_apply, insertion_adjoint_apply, insertion, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  simp only [(idx_injective B).eq_iff]

theorem insertion_cogram : insertion B * (insertion B)ᴴ = coordProj B.mask := by
  ext i j
  simp only [Matrix.mul_apply, insertion_adjoint_apply, insertion, coordProj, diagonal_apply]
  by_cases hi : B.mask i = true
  · let p := Fintype.equivFin (Support B.mask) ⟨i, hi⟩
    have hp : idx B p = i := congrArg (fun x : Support B.mask => x.val)
      ((Fintype.equivFin (Support B.mask)).symm_apply_apply ⟨i, hi⟩)
    rw [Finset.sum_eq_single p]
    · by_cases h : i = j
      · subst j
        simp [hp, hi]
      · simp [hp, h, Ne.symm h]
    · intro q _ hq
      have hne : i ≠ idx B q := fun h => hq ((idx_injective B) (h.symm.trans hp.symm))
      rw [ite_eq_right hne, zero_mul]
    · simp
  · have hz (p : D) : i ≠ idx B p := by
      intro h
      apply hi
      exact h.symm ▸ ((Fintype.equivFin (Support B.mask)).symm p).property
    rcases eq_or_ne i j with rfl | h
    · simp [hz, hi]
    · simp [hz, h]

def inflate (X : N) : M := insertion B * X * (insertion B)ᴴ

theorem inflate_one : inflate B 1 = coordProj B.mask := by
  rw [inflate, Matrix.mul_one, insertion_cogram]

theorem inflate_mul (X Y : N) : inflate B (X * Y) = inflate B X * inflate B Y := by
  unfold inflate
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (insertion B)ᴴ (insertion B), insertion_gram, Matrix.one_mul]

theorem inflate_sub (X Y : N) : inflate B (X - Y) = inflate B X - inflate B Y := by
  simp only [inflate, Matrix.mul_sub, Matrix.sub_mul]

theorem inflate_adjoint (X : N) : inflate B Xᴴ = (inflate B X)ᴴ := by
  simp only [inflate, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem inflate_pos {X : N} (h : X.PosSemidef) : (inflate B X).PosSemidef := by
  simpa only [inflate, conjTranspose_conjTranspose] using
    h.conjTranspose_mul_mul_same (insertion B)ᴴ

theorem inflate_at (X : N) (p q : D) : inflate B X (idx B p) (idx B q) = X p q := by
  have hL (v : D) : (insertion B * X) (idx B p) v = X p v := by
    simp only [Matrix.mul_apply, insertion, (idx_injective B).eq_iff, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [inflate, Matrix.mul_apply, hL, insertion_adjoint_apply, (idx_injective B).eq_iff,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem coords_action_symm_inflate (X : N) :
    coords B ((action B).symm (inflate B X)) = X := by
  unfold coords
  rw [StarAlgEquiv.apply_symm_apply]
  ext p q
  exact inflate_at B X p q

theorem pos_of_action_pos {X : M} (h : (action B X).PosSemidef) : X.PosSemidef := by
  have h' : ((B.W : M)ᴴ * X * (B.W : M)).PosSemidef := by
    simpa only [action, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      star_eq_conjTranspose, conjTranspose_conjTranspose] using h
  exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff
    (Unitary.isUnit_coe (U := B.W))).mp h'

set_option maxHeartbeats 1600000 in
-- Pull both Gram inequalities back under the exact corner coordinates.
def of_contraction (X : N) (h₁ : (1 - Xᴴ * X).PosSemidef) (h₂ : (1 - X * Xᴴ).PosSemidef) :
    Test Q := by
  let Y := (action B).symm (inflate B X)
  have hY : action B Y = inflate B X := StarAlgEquiv.apply_symm_apply _ _
  have hLeft : Q * Y = Y := by
    apply (action B).injective
    rw [map_mul]
    change action B Q * action B Y = action B Y
    rw [action_coord, hY, ← inflate_one, ← inflate_mul, one_mul]
  have hRight : Y * Q = Y := by
    apply (action B).injective
    rw [map_mul]
    change action B Y * action B Q = action B Y
    rw [action_coord, hY, ← inflate_one, ← inflate_mul, mul_one]
  have hAdj : action B Yᴴ = inflate B Xᴴ := by
    rw [← star_eq_conjTranspose, map_star, hY, star_eq_conjTranspose, inflate_adjoint]
  refine ⟨Y, hLeft, hRight, pos_of_action_pos B ?_, pos_of_action_pos B ?_⟩
  · rw [map_sub, map_mul]
    change (action B Q - action B Yᴴ * action B Y).PosSemidef
    rw [action_coord, hAdj, hY, ← inflate_one, ← inflate_mul, ← inflate_sub]
    exact inflate_pos B h₁
  · rw [map_sub, map_mul]
    change (action B Q - action B Y * action B Yᴴ).PosSemidef
    rw [action_coord, hAdj, hY, ← inflate_one, ← inflate_mul, ← inflate_sub]
    exact inflate_pos B h₂

theorem of_contraction_coords (X : N) (h₁ : (1 - Xᴴ * X).PosSemidef)
    (h₂ : (1 - X * Xᴴ).PosSemidef) :
    coords B (of_contraction B X h₁ h₂).val = X :=
  coords_action_symm_inflate B X

variable {J : Type} [Fintype J] [DecidableEq J]

theorem coefficient_gram (A : Atoms J (Fin (rank B))) (f : J → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    (1 - (form A f)ᴴ * form A f).PosSemidef := by
  let g (j : J) := Real.sqrt (1 - f j * f j)
  have hg (j : J) : g j * g j = 1 - f j * f j := by
    apply Real.mul_self_sqrt
    have h := mul_le_mul_of_nonneg_right (hf j) (abs_nonneg (f j))
    rw [one_mul, ← pow_two, sq_abs] at h
    nlinarith only [h, hf j]
  have hP := Matrix.posSemidef_conjTranspose_mul_self (form A g)
  rw [(form_hermitian A g).eq, form_mul,
    show (fun j => g j * g j) = (fun j => 1 - f j * f j) from funext hg,
    ← form_sub, ← form_mul, form_one] at hP
  simpa only [(form_hermitian A f).eq] using hP

theorem exists_coefficient_test (A : Atoms J (Fin (rank B))) (f : J → ℝ)
    (hf : ∀ j, |f j| ≤ 1) (X : N) (hX : X = form A f) :
    ∃ test : Test Q, coords B test.val = X := by
  have h₁ := coefficient_gram B A f hf
  have h₂ : (1 - form A f * (form A f)ᴴ).PosSemidef := by
    rw [(form_hermitian A f).eq]
    simpa only [(form_hermitian A f).eq] using h₁
  subst X
  exact ⟨of_contraction B (form A f) h₁ h₂, of_contraction_coords B (form A f) h₁ h₂⟩

end Papers.LowTotalDegree.BCSHalting.CornerCoefficientTestLift
