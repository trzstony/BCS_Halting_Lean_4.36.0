module

public import Papers.LowTotalDegree.BCSHalting.ALTScalarPinchEstimate
public import Papers.LowTotalDegree.BCSHalting.UniformWordProjections
public import Papers.LowTotalDegree.BCSHalting.CenterDiagonalTwirl
public import Papers.LowTotalDegree.BCSHalting.CenterBoundedTwirl
import Mathlib.Tactic

/-! Pinching to an arbitrary orthogonal partition is exactly the
average of conjugations by its finite signed block unitaries. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualPinchTwirl
open Matrix Finset UniformWordProjections ALTScalarPinchEstimate CenterSpectralContraction
open Cslib.BitString CenterDiagonalTwirl UniformWordSigns
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "D" => Matrix I I ℂ

def partitionSign (E : J → Matrix I I ℂ) (s : J → Bool) : Matrix I I ℂ :=
  UniformWordProjections.weighted E (fun j => Cslib.BitString.signVal (s j))

theorem partitionSign_isSymmetry (P : J → D) (hP : Partition P) (σ : J → Bool) :
    (partitionSign P σ)ᴴ = partitionSign P σ ∧ partitionSign P σ * partitionSign P σ = 1 := by
  refine ⟨(weighted_hermitian hP _).eq, ?_⟩
  unfold partitionSign
  rw [weighted_square hP]
  simp only [pow_two, signVal_mul_self, one_smul, hP.sum_eq]

def signedUnit (E : J → Matrix I I ℂ) (hE : Partition E) (s : J → Bool) : unitary (Matrix I I ℂ) :=
  ⟨partitionSign E s, Unitary.mem_iff.mpr <| by
    obtain ⟨hH, hU⟩ := partitionSign_isSymmetry E hE s
    change (partitionSign E s)ᴴ * partitionSign E s = 1 ∧
      partitionSign E s * (partitionSign E s)ᴴ = 1
    rw [hH]
    exact ⟨hU, hU⟩⟩

theorem conj_expansion (P : J → D) (hP : Partition P) (s : J → Bool) (X : D) :
    conjugate (signedUnit P hP s) X =
      ∑ j, ∑ k, (signVal (s j) * signVal (s k)) • (P j * X * P k) := by
  change partitionSign P s * X * (partitionSign P s)ᴴ = _
  rw [(partitionSign_isSymmetry P hP s).1]
  simp only [partitionSign, weighted, Matrix.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm,
    RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.ofReal_mul,
    RCLike.ofReal_eq_complex_ofReal]
  simp_rw [smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp [mul_comm]

theorem pinch_twirl [DecidableEq J] (P : J → D) (hP : Partition P) (X : D) :
    ((Fintype.card (J → Bool) : ℝ)⁻¹) • ∑ s, conjugate (signedUnit P hP s) X =
      pinch P X := by
  classical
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

end Papers.LowTotalDegree.BCSHalting.ALTActualPinchTwirl
