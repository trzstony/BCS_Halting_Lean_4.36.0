import AuxiliaryStepOne
import Mathlib.Tactic

/-! The finite-coordinate auxiliary projection is an orbit average and
can be applied to bounded representatives without increasing the bound. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.AuxiliaryGap

open Matrix
open Papers.LowTotalDegree.BCSHalting
open EffectiveMatrixSOS HilbertSubgroupProjection
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

noncomputable section

theorem finite_group_projection_average {G H : Type} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* H ≃ₗᵢ[ℂ] H) (x : H) :
    (fixed π ⊤).starProjection x = (Fintype.card G : ℂ)⁻¹ • ∑ g, π g x := by
  classical
  have c0 : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro k _
    change π k ((Fintype.card G : ℂ)⁻¹ • ∑ g, π g x) = (Fintype.card G : ℂ)⁻¹ • ∑ g, π g x
    simp only [map_smul, map_sum]
    congr 1
    have h := Equiv.sum_comp (Equiv.mulLeft k) (fun g => π g x)
    change (∑ g, π (k * g) x) = _ at h
    simp_rw [act_mul] at h
    exact h
  · intro w hw
    have hpair (g : G) : ⟪π g x,w⟫_ℂ = ⟪x,w⟫_ℂ := calc
      _ = ⟪π g x, π g w⟫_ℂ := by rw [hw g (Subgroup.mem_top g)]
      _ = _ := (π g).inner_map_map x w
    rw [inner_sub_left, inner_smul_left, sum_inner]
    simp_rw [hpair]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, map_inv₀, map_natCast,
      ← mul_assoc, inv_mul_cancel₀ c0, one_mul, sub_self]

variable {G K : Type} [Group G] [Fintype G] [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ

def matrixOrbitAverage (ρ : G →* unitary M) (X : M) : M :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, conjugate (ρ g) X

theorem matrixProjection_average (ρ : G →* unitary M) (X : M) :
    MatrixConjugationRepresentation.vecEquiv.symm
      ((fixed (MatrixConjugationRepresentation.rep.comp ρ) ⊤).starProjection (EffectiveMatrixSOS.vec X)) =
        matrixOrbitAverage ρ X := by
  apply MatrixConjugationRepresentation.vecEquiv.injective
  rw [LinearEquiv.apply_symm_apply, finite_group_projection_average]
  simp only [matrixOrbitAverage, map_smul, map_sum]
  rfl

/-- Uniform coordinate bound in the concrete two-sided multiplication
form used by the tracial matrix quotient. -/
theorem matrixOrbitAverage_preserves_bound (ρ : G →* unitary M) (X : M) (B : ℝ)
    (hX : ∀ Z : M, ‖X * Z‖ ≤ B * ‖Z‖ ∧ ‖Z * X‖ ≤ B * ‖Z‖) (Z : M) :
    ‖matrixOrbitAverage ρ X * Z‖ ≤ B * ‖Z‖ ∧
      ‖Z * matrixOrbitAverage ρ X‖ ≤ B * ‖Z‖ := by
  classical
  have hl (g : G) : ‖conjugate (ρ g) X * Z‖ ≤ B * ‖Z‖ := by
    let U := ρ g
    change ‖((U : M) * X * (U : M)ᴴ) * Z‖ ≤ B * ‖Z‖
    rw [mul_assoc, mul_assoc, SlofstraSixRows.frobenius_unitary_mul U]
    change ‖X * (((star U : unitary M) : M) * Z)‖ ≤ B * ‖Z‖
    have h := (hX (((star U : unitary M) : M) * Z)).1
    rwa [SlofstraSixRows.frobenius_unitary_mul (star U) Z] at h
  have hr (g : G) : ‖Z * conjugate (ρ g) X‖ ≤ B * ‖Z‖ := by
    let U := ρ g
    change ‖Z * ((U : M) * X * (U : M)ᴴ)‖ ≤ B * ‖Z‖
    rw [← mul_assoc, ← mul_assoc]
    change ‖Z * (U : M) * X * ((star U : unitary M) : M)‖ ≤ B * ‖Z‖
    rw [SlofstraSixRows.frobenius_mul_unitary (star U)]
    have h := (hX (Z * (U : M))).2
    rwa [SlofstraSixRows.frobenius_mul_unitary U Z] at h
  have c0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmean (f : G → M) (h : ∀ g, ‖f g‖ ≤ B * ‖Z‖) :
      ‖(Fintype.card G : ℂ)⁻¹ • ∑ g, f g‖ ≤ B * ‖Z‖ := by
    have hh : ‖∑ g, f g‖ ≤ ∑ _g : G, B * ‖Z‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => h g)
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ c0, one_mul]
  constructor
  · rw [matrixOrbitAverage, smul_mul_assoc, Finset.sum_mul]
    exact hmean _ hl
  · rw [matrixOrbitAverage, mul_smul_comm, Finset.mul_sum]
    exact hmean _ hr

variable (F I : Type) [Field F] [Fintype (Points F)] [Finite F] [Fintype I] [DecidableEq I]

theorem auxiliaryProjection_preserves_bound (X : AuxMatrix F I) (B : ℝ)
    (hX : ∀ Z : AuxMatrix F I, ‖X * Z‖ ≤ B * ‖Z‖ ∧ ‖Z * X‖ ≤ B * ‖Z‖)
    (Z : AuxMatrix F I) :
    ‖auxiliaryProjection F I X * Z‖ ≤ B * ‖Z‖ ∧
      ‖Z * auxiliaryProjection F I X‖ ≤ B * ‖Z‖ := by
  let _ := Fintype.ofFinite (SL3 F)
  have h := matrixProjection_average (amplifiedMatrixRep F I) X
  change auxiliaryProjection F I X = _ at h
  rw [h]
  exact matrixOrbitAverage_preserves_bound _ _ _ hX Z

end

end HaltingLCS.AuxiliaryGap
