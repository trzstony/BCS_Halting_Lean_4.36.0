module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitCoefficients
public import Papers.LowTotalDegree.ProjectionPCPFieldBitDual
import Mathlib.Tactic

/-! The exact basis images of the mathematical evaluation map, including
the ignored auxiliary-coordinate columns. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitEvalBasis

open Finset ProjectionPCPFieldBitDual ProjectionPCPFieldBitCoefficients

local notation "Bit" => ZMod 2

variable {F : Type} [Field F] [Algebra Bit F] {d k w : ℕ}
variable (b : F ≃ₗ[Bit] (Fin k → Bit))

theorem coeff_unit_inl (i j : Fin (d + 1)) (r : Fin k) :
    coeff b (unitBit (.inl (i, r) : Index d k (Fin w))) j =
      if j = i then b.symm (unitBit r) else 0 := by
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    apply congrArg b.symm
    funext t
    simp [unitBit, Pi.single_apply]
  · rw [ite_eq_right h, ← map_zero b.symm]
    apply congrArg b.symm
    funext t
    simp [unitBit, h]

theorem coeff_unit_inr (a : Fin w) (j : Fin (d + 1)) :
    coeff b (unitBit (.inr a : Index d k (Fin w))) j = 0 := by
  rw [← map_zero b.symm]
  apply congrArg b.symm
  funext t
  simp [unitBit]

theorem fieldEval_unit_inl (z : F) (i : Fin (d + 1)) (r : Fin k) :
    fieldEval b z (unitBit (.inl (i, r) : Index d k (Fin w))) = b.symm (unitBit r) * z ^ i.val := by
  change (∑ j : Fin (d + 1), coeff b (unitBit (.inl (i, r) : Index d k (Fin w))) j * z ^ j.val) = _
  rw [sum_eq_single i]
  · rw [coeff_unit_inl, ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_unit_inl, ite_eq_right hj, zero_mul]
  · intro hn
    exact (hn (mem_univ _)).elim

theorem fieldEval_unit_inr (z : F) (a : Fin w) :
    fieldEval b z (unitBit (.inr a : Index d k (Fin w))) = 0 := by
  change (∑ j : Fin (d + 1), coeff b (unitBit (.inr a : Index d k (Fin w))) j * z ^ j.val) = _
  simp only [coeff_unit_inr, zero_mul, sum_const_zero]

end Papers.LowTotalDegree.ProjectionPCPFieldBitEvalBasis
