module

public import Papers.LowTotalDegree.BCSHalting.CenterCyclicDiagonal
public import Papers.LowTotalDegree.BCSHalting.CenterSpectralContraction
public import CslibFrontier.Probability.BitString.Rademacher
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.KWiseIndependent.TugOfWar
import Mathlib.Tactic

/-! Uniform finite diagonal sign conjugation pinches a matrix to
its exact diagonal in any finite coordinate basis. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterDiagonalTwirl
open Matrix Finset Cslib.BitString CenterSpectralContraction
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "D" => Matrix I I ℂ

def signDiagonal (s : I → Bool) : D := diagonal fun i => (signVal (s i) : ℂ)

omit [Fintype I] in
theorem signDiagonal_adjoint (s : I → Bool) : (signDiagonal s)ᴴ = signDiagonal s := by
  simp [signDiagonal, Matrix.diagonal_conjTranspose]

theorem signDiagonal_square (s : I → Bool) : signDiagonal s * signDiagonal s = 1 := by
  unfold signDiagonal
  rw [Matrix.diagonal_mul_diagonal]
  have h (i : I) : (signVal (s i) : ℂ) * (signVal (s i) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (s i)
  simp_rw [h, Matrix.diagonal_one]

def signUnitary (s : I → Bool) : unitary D :=
  ⟨signDiagonal s, Unitary.mem_iff.mpr <| by
    change (signDiagonal s)ᴴ * signDiagonal s = 1 ∧ signDiagonal s * (signDiagonal s)ᴴ = 1
    rw [signDiagonal_adjoint]
    exact ⟨signDiagonal_square s, signDiagonal_square s⟩⟩

theorem sign_conjugate_apply (s : I → Bool) (X : D) (i j : I) :
    conjugate (signUnitary s) X i j = (signVal (s i) * signVal (s j)) • X i j := by
  change (signDiagonal s * X * (signDiagonal s)ᴴ) i j = _
  rw [signDiagonal_adjoint, signDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

theorem sign_correlation (i j : I) :
    (𝔼 s : I → Bool, signVal (s i) * signVal (s j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [signVal_mul_self, Fintype.expect_const, ite_true]
  · rw [ite_eq_right h]
    exact (Cslib.Probability.isKWiseIndependentHash_id (X := I) (Y := Bool) 2).expect_sign_mul_sign
      expect_bool_signVal h

theorem sign_twirl (X : D) :
    ((Fintype.card (I → Bool) : ℝ)⁻¹) •
      ∑ s, conjugate (signUnitary s) X = diagonal (fun i => X i i) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, sign_conjugate_apply, ← sum_smul, smul_smul]
  have he : ((Fintype.card (I → Bool) : ℝ)⁻¹) *
      (∑ s : I → Bool, signVal (s i) * signVal (s j)) = if i = j then 1 else 0 := by
    rw [mul_comm, ← div_eq_mul_inv, ← Fintype.expect_eq_sum_div_card, sign_correlation]
  rw [he]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

end Papers.LowTotalDegree.BCSHalting.CenterDiagonalTwirl
