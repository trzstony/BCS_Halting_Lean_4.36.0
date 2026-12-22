import NativeMIPFairBranch
import NativeMIPVerifierTable
import NativeOneRoundBranch

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix MIPRE NativeSequentialUnitaryDensity
open scoped BigOperators Kronecker
noncomputable section

/-- Conjugate the fixed modulo answer PVM by the history unitary. -/
def unitaryPVM {X : Type*} (d a : ℕ) (ha : 0 < a)
    (U : X → Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup _ ℂ) :
    ProjectiveMeasurement X (Fin a) (Matrix (Fin d) (Fin d) ℂ) where
  M x b := (U x)ᴴ * answerProjector d a b * U x
  selfAdjoint x b := by
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,answerProjector_herm,Matrix.mul_assoc]
  projective x b := by
    have hu : U x * (U x)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU x)
    let P := answerProjector d a b
    calc
      _ = (U x)ᴴ * P * (U x * (U x)ᴴ) * P * U x := by
        dsimp [P]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu,mul_one,Matrix.mul_assoc ((U x)ᴴ),answerProjector_idem]
  normalized x := by
    rw [← Matrix.sum_mul,← Matrix.mul_sum,answerProjector_sum d a ha,mul_one]
    exact Matrix.mem_unitaryGroup_iff'.mp (hU x)

theorem star_dot_energy {m : Type*} [Fintype m] (v : m → ℂ) :
    star v ⬝ᵥ v = (energy v : ℂ) := by
  simp only [dotProduct,Pi.star_apply,energy,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,
    RCLike.star_def]

def normalizedVector {m : Type*} [Fintype m] (v : m → ℂ) : m → ℂ :=
  ((Real.sqrt (energy v))⁻¹ : ℝ) • v

theorem normalizedVector_unit {m : Type*} [Fintype m] [DecidableEq m] (v : m → ℂ) (hv : v ≠ 0) :
    star (normalizedVector v) ⬝ᵥ normalizedVector v = 1 := by
  have hpos := energy_pos hv
  have hsq := Real.sq_sqrt hpos.le
  have hn : (Real.sqrt (energy v)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  unfold normalizedVector
  rw [star_smul,star_trivial,smul_dotProduct,dotProduct_smul,star_dot_energy]
  rw [Complex.real_smul,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_mul]
  have h : (Real.sqrt (energy v))⁻¹ * ((Real.sqrt (energy v))⁻¹ * energy v) = 1 := by
    field_simp
    nlinarith
  rw [h,Complex.ofReal_one]

theorem normalized_born {m : Type*} [Fintype m] [DecidableEq m] (v : m → ℂ) (M : Matrix m m ℂ)
    (hv : v ≠ 0) :
    (star (normalizedVector v) ⬝ᵥ (M *ᵥ normalizedVector v)).re =
      (star v ⬝ᵥ (M *ᵥ v)).re / energy v := by
  have hpos := energy_pos hv
  have hn : Real.sqrt (energy v) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hs : ((Real.sqrt (energy v))⁻¹)^2 = (energy v)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hpos.le]
  unfold normalizedVector
  rw [star_smul,star_trivial,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  -- Both real scalar factors multiply to the reciprocal energy.
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv]
  rw [← mul_assoc,← pow_two,hs,mul_comm]

end
end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.unitaryPVM
#print axioms HaltingLCS.NativeAdaptiveTranscript.normalizedVector_unit
#print axioms HaltingLCS.NativeAdaptiveTranscript.normalized_born
