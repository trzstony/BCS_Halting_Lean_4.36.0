module

public import Papers.LowTotalDegree.BCSHalting.ALTDiagonalSeparation
public import Papers.LowTotalDegree.BCSHalting.CenterDiagonalTwirl
public import Papers.LowTotalDegree.BCSHalting.CenterBoundedTwirl
import Mathlib.Tactic

/-! Pinching to an arbitrary orthogonal partition is exactly the
average of conjugations by its finite signed block unitaries. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterPinchTwirl
open Matrix Finset UniformWordProjections ALTDiagonalSeparation CenterSpectralContraction
open Cslib.BitString CenterDiagonalTwirl
open scoped BigOperators Matrix.Norms.Frobenius

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "D" => Matrix I I ℂ

def signedUnit (P : J → D) (hP : Partition P) (s : J → Bool) : unitary D := by
  refine ⟨diagSign P s, ?_⟩
  apply Unitary.mem_iff.mpr
  obtain ⟨hH, hU⟩ := diagSign_isSymmetry P hP s
  change (diagSign P s)ᴴ * diagSign P s = 1 ∧ diagSign P s * (diagSign P s)ᴴ = 1
  rw [hH]
  exact ⟨hU, hU⟩

omit [DecidableEq J] in
theorem conj_expansion (P : J → D) (hP : Partition P) (s : J → Bool) (X : D) :
    CenterSpectralContraction.conjugate (signedUnit P hP s) X =
      ∑ j : J, ∑ k : J,
        (((signVal (s j) * signVal (s k)) : ℝ) • (P j * X * P k) : D) := by
  change diagSign P s * X * (diagSign P s)ᴴ = _
  rw [(diagSign_isSymmetry P hP s).1]
  simp only [diagSign, weighted, Matrix.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_sum, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.ofReal_mul,
    RCLike.ofReal_eq_complex_ofReal]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp [mul_comm]

theorem pinch_twirl (P : J → D) (hP : Partition P) (X : D) :
    ((Fintype.card (J → Bool) : ℝ)⁻¹) •
      ∑ s, CenterSpectralContraction.conjugate (signedUnit P hP s) X =
      pinch P X := by
  simp_rw [conj_expansion]
  rw [Finset.sum_comm (s := (univ : Finset (J → Bool))) (t := (univ : Finset J))]
  rw [smul_sum]
  unfold pinch
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_comm, smul_sum]
  have he (k : J) : (Fintype.card (J → Bool) : ℝ)⁻¹ *
      (∑ s : J → Bool, signVal (s j) * signVal (s k)) = if j = k then 1 else 0 := by
    rw [mul_comm, ← div_eq_mul_inv, ← Fintype.expect_eq_sum_div_card, sign_correlation]
  simp_rw [← sum_smul, smul_smul, he]
  rw [sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

end Papers.LowTotalDegree.BCSHalting.CenterPinchTwirl
