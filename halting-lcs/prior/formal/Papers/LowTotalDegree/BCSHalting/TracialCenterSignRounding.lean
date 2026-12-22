module

public import Papers.LowTotalDegree.BCSHalting.CenterSignRounding
public import Papers.LowTotalDegree.BCSHalting.TracialQuotientStar
import Mathlib.Tactic

/-! The coordinate conditional-center sign maps induce the actual action
in the tracial matrix quotient whenever the conjugate has an internal
center representative. Every real-center involution in that quotient
also lifts to genuine coordinate signs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterSignRounding

open Matrix Filter Topology CenterSignRounding TracialMatrixQuotient
open scoped Matrix.Norms.Frobenius

variable {I : Type} (dim : I → ℕ) (l : Filter I)
variable {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A : ∀ i, Atoms (J i) (Fin (dim i)))

theorem norm₂_sq (i : I) (X : M dim i) :
    norm₂ dim i X ^ 2 = ‖X‖ ^ 2 / dim i := by
  rw [norm₂, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

def roundedUnits (X : TracialUnitaryQuotient.Seqs dim) : TracialUnitaryQuotient.Seqs dim :=
  fun i => ⟨rounded (A i) (X i).val, rounded_mem (A i) (X i).val⟩

/-- Any unitary representative of an element of the internal real
center can be rounded coordinatewise without changing its limit class. -/
theorem rounded_eq_of_center_representative (X : TracialUnitaryQuotient.Seqs dim)
    (Y : BSeq dim) (f : ∀ i, J i → ℝ) (hY : ∀ i, Y.val i = form (A i) (f i))
    (hEq : q dim l (unitaryMatrix dim X) = q dim l Y) :
    q dim l (unitaryMatrix dim X) = q dim l (unitaryMatrix dim (roundedUnits dim A X)) := by
  have hlim := (q_eq_iff dim l (unitaryMatrix dim X) Y).mp hEq
  apply (q_eq_iff dim l _ _).mpr
  have hUpper : Tendsto
      (fun i => Real.sqrt 2 * norm₂ dim i ((X i).val - Y.val i)) l (𝓝 0) := by
    simpa only [unitaryMatrix, mul_zero] using tendsto_const_nhds.mul hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun i => norm₂_nonneg dim i _) ?_
  intro i
  have h := rounded_error_le_candidate (A i) (X i) (f i)
  rw [← hY i] at h
  apply (sq_le_sq₀ (norm₂_nonneg dim i _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm₂_nonneg dim i _))).mp
  change norm₂ dim i ((X i).val - rounded (A i) (X i).val) ^ 2 ≤
    (Real.sqrt 2 * norm₂ dim i ((X i).val - Y.val i)) ^ 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), norm₂_sq, norm₂_sq,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

/-- The exact signs obtained by rounding an arbitrary real-center family. -/
def signUnits (f : ∀ i, J i → ℝ) : TracialUnitaryQuotient.Seqs dim := fun i => by
  refine ⟨form (A i) (fun j => sign (f i j)), ?_⟩
  have hH : star (form (A i) (fun j => sign (f i j))) = form (A i) (fun j => sign (f i j)) :=
    form_hermitian (A i) _
  have hS : form (A i) (fun j => sign (f i j)) * form (A i) (fun j => sign (f i j)) = 1 := by
    rw [form_mul, ← form_one (A i)]
    congr 1
    funext j
    rw [← pow_two, sign_sq]
  exact ⟨by rw [hH, hS], by rw [hH, hS]⟩

/-- An involution already represented in the real center lifts to
coordinate Hermitian unitaries. This does not assume a unitary lift. -/
theorem lift_center_involution (Y : BSeq dim) (f : ∀ i, J i → ℝ)
    (hY : ∀ i, Y.val i = form (A i) (f i))
    (hSq : q dim l Y * q dim l Y = 1) :
    q dim l Y = q dim l (unitaryMatrix dim (signUnits dim A f)) := by
  have hh : q dim l (Y * Y) = q dim l 1 :=
    ((q dim l).map_mul Y Y).trans (hSq.trans (q dim l).map_one.symm)
  have hlim := (q_eq_iff dim l (Y * Y) 1).mp hh
  apply (q_eq_iff dim l _ _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun i => norm₂_nonneg dim i _) ?_
  intro i
  have h := center_sign_error (A i) (f i)
  rw [← hY i] at h
  apply (sq_le_sq₀ (norm₂_nonneg dim i _) (norm₂_nonneg dim i _)).mp
  change norm₂ dim i (Y.val i - form (A i) (fun j => sign (f i j))) ^ 2 ≤
    norm₂ dim i (Y.val i * Y.val i - 1) ^ 2
  rw [norm₂_sq, norm₂_sq]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem signUnits_hermitian (f : ∀ i, J i → ℝ) (i : I) :
    ((signUnits dim A f i).val).IsHermitian :=
  form_hermitian (A i) _

end Papers.LowTotalDegree.BCSHalting.TracialCenterSignRounding
