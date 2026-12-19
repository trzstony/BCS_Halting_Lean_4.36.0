module

public import Papers.LowTotalDegree.BCSHalting.TracialBoundedClosure
public import Papers.LowTotalDegree.BCSHalting.TracialHilbertCore
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! Uniformly bounded matrix families form convex sets preserved by
unitary conjugation, with no increase in the multiplier bound. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBoundedAlgebra

open Matrix TracialMatrixQuotient TracialBoundedClosure
open BaseRestrictionGap (U)
open SlofstraSixRows (frobenius_unitary_mul frobenius_mul_unitary)
open scoped Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ)

private theorem norm_combo {n : Type} [Fintype n] {a b M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (X Y : Matrix n n ℂ)
    (hx : ‖X‖ ≤ M) (hy : ‖Y‖ ≤ M) :
    ‖(a : ℂ) • X + (b : ℂ) • Y‖ ≤ M := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul, hab, one_mul])

theorem bound_combo {K a b : ℝ} (X Y : BSeq dim) (hX : BoundBy dim K X) (hY : BoundBy dim K Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    BoundBy dim K ((a : ℂ) • X + (b : ℂ) • Y) := by
  intro i R
  change ‖((a : ℂ) • X.val i + (b : ℂ) • Y.val i) * R‖ ≤ _ ∧
    ‖R * ((a : ℂ) • X.val i + (b : ℂ) • Y.val i)‖ ≤ _
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  exact ⟨norm_combo ha hb hab _ _ (hX i R).1 (hY i R).1,
    norm_combo ha hb hab _ _ (hX i R).2 (hY i R).2⟩

theorem carrier_convex {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : BSeq dim →ₗ[ℂ] H) (K : ℝ) : Convex ℝ (carrier dim f K) := by
  rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩ a b ha hb hab
  refine ⟨(a : ℂ) • A + (b : ℂ) • B, bound_combo dim A B hA hB ha hb hab, ?_⟩
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_add, map_smul]
  rfl

def conjugated (A : TracialUnitaryQuotient.Seqs dim) (B : BSeq dim) : BSeq dim :=
  unitaryMatrix dim A * B * unitaryMatrix dim A⁻¹

theorem bound_conjugated {K : ℝ} (A : TracialUnitaryQuotient.Seqs dim) (B : BSeq dim)
    (hB : BoundBy dim K B) : BoundBy dim K (conjugated dim A B) := by
  intro i X
  change ‖((A i).val * B.val i * ((A i)⁻¹ : U (Fin (dim i))).val) * X‖ ≤ _ ∧
    ‖X * ((A i).val * B.val i * ((A i)⁻¹ : U (Fin (dim i))).val)‖ ≤ _
  constructor
  · rw [mul_assoc, mul_assoc, frobenius_unitary_mul]
    have h := (hB i (((A i)⁻¹ : U (Fin (dim i))).val * X)).1
    rwa [frobenius_unitary_mul] at h
  · rw [← mul_assoc, frobenius_mul_unitary, ← mul_assoc]
    have h := (hB i (X * (A i).val)).2
    rwa [frobenius_mul_unitary] at h

end Papers.LowTotalDegree.BCSHalting.TracialBoundedAlgebra
