import NativeSequentialPathScore
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeSequentialUnitaryDensity
open Matrix
open scoped BigOperators ComplexOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A normalized mixed input representing a nonzero pure vector. -/
noncomputable def rankOneDensity (v : m → ℂ) : Matrix m m ℂ :=
  (energy v)⁻¹ • vecMulVec v (star v)

theorem energy_outer_trace (v : m → ℂ) :
    (vecMulVec v (star v)).trace = (energy v : ℂ) := by
  simp only [Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,energy,Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self,RCLike.star_def]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem rankOneDensity_pos (v : m → ℂ) (hv : v ≠ 0) :
    (rankOneDensity v).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star v).smul (inv_nonneg.mpr (energy_pos hv).le)

theorem rankOneDensity_trace (v : m → ℂ) (hv : v ≠ 0) :
    (rankOneDensity v).trace = 1 := by
  rw [rankOneDensity,Matrix.trace_smul,energy_outer_trace]
  change ((energy v)⁻¹ : ℝ) • (energy v : ℂ) = 1
  rw [Complex.real_smul,← Complex.ofReal_mul, inv_mul_cancel₀ (energy_pos hv).ne']
  norm_num

theorem trace_branch_outer (v : m → ℂ) (M : Matrix m m ℂ) :
    (M * vecMulVec v (star v) * Mᴴ).trace.re = energy (M *ᵥ v) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,energy_outer_trace]
  exact Complex.ofReal_re _

theorem trace_branch_rankOne (v : m → ℂ) (M : Matrix m m ℂ) :
    (M * rankOneDensity v * Mᴴ).trace.re = energy (M *ᵥ v) / energy v := by
  rw [rankOneDensity,mul_smul_comm,smul_mul_assoc,Matrix.trace_smul]
  rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [trace_branch_outer,div_eq_mul_inv,mul_comm]

theorem rankOne_score (L : List (ℚ × Matrix m m ℂ)) (v : m → ℂ) :
    ((L.map fun b => (b.1 : ℝ) * (b.2 * rankOneDensity v * b.2ᴴ).trace.re).sum) =
      ((L.map fun b => (b.1 : ℝ) * energy (b.2 *ᵥ v)).sum) / energy v := by
  induction L with
  | nil => simp
  | cons b l ih =>
    change (b.1 : ℝ) * (b.2 * rankOneDensity v * b.2ᴴ).trace.re +
      ((l.map fun b => (b.1 : ℝ) * (b.2 * rankOneDensity v * b.2ᴴ).trace.re).sum) = _
    rw [ih,trace_branch_rankOne]
    simp only [List.map_cons,List.sum_cons,add_div]
    ring

end HaltingLCS.NativeSequentialUnitaryDensity
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.rankOneDensity_pos
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.rankOneDensity_trace
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.rankOne_score
