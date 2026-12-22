module
public import Papers.LowTotalDegree.BCSHalting.UniformWordMatrix
public import Papers.LowTotalDegree.BCSHalting.CornerWordTransport
import Mathlib.Tactic

/-! Orthogonal block-diagonal matrices assemble to one admissible
contraction for the global uniform and SOS estimates. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BlockDiagonalContractions
open Matrix Finset UniformWordProjections CornerWordTransport
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius
variable {n Y : Type} [Fintype n] [DecidableEq n] [Fintype Y]
local notation "M" => Matrix n n ℂ

theorem extract {q : Y → M} (hq : Partition q) (X : Y → M)
    (hl : ∀ y, q y * X y = X y) (hr : ∀ y, X y * q y = X y) (y : Y) :
    q y * (∑ z, X z) = X y ∧ (∑ z, X z) * q y = X y := by
  classical
  constructor
  · rw [Matrix.mul_sum, sum_eq_single_of_mem y (mem_univ _)]
    · exact hl y
    · intro z _ hz
      calc
        q y * X z = q y * (q z * X z) := by rw [hl z]
        _ = _ := by rw [← Matrix.mul_assoc, hq.orth y z (Ne.symm hz), zero_mul]
  · rw [Matrix.sum_mul, sum_eq_single_of_mem y (mem_univ _)]
    · exact hr y
    · intro z _ hz
      calc
        X z * q y = (X z * q z) * q y := by rw [hr z]
        _ = _ := by rw [Matrix.mul_assoc, hq.orth z y hz, mul_zero]

theorem gram_sum {q : Y → M} (hq : Partition q) (X : Y → M)
    (hl : ∀ y, q y * X y = X y) :
    (∑ y, X y)ᴴ * (∑ y, X y) = ∑ y, (X y)ᴴ * X y := by
  classical
  rw [conjTranspose_sum, Matrix.sum_mul]
  apply sum_congr rfl
  intro y _
  rw [Matrix.mul_sum, sum_eq_single_of_mem y (mem_univ _)]
  intro z _ hzy
  have hh : (X y)ᴴ * q y = (X y)ᴴ := by
    have h := congrArg Matrix.conjTranspose (hl y)
    simpa only [conjTranspose_mul, (hq.pos y).isHermitian.eq] using h
  calc
    (X y)ᴴ * X z = ((X y)ᴴ * q y) * (q z * X z) := by rw [hh, hl z]
    _ = _ := by rw [← Matrix.mul_assoc _ (q z), Matrix.mul_assoc _ (q y),
      hq.orth _ _ (Ne.symm hzy), mul_zero, zero_mul]

theorem cogram_sum {q : Y → M} (hq : Partition q) (X : Y → M)
    (hr : ∀ y, X y * q y = X y) :
    (∑ y, X y) * (∑ y, X y)ᴴ = ∑ y, X y * (X y)ᴴ := by
  have h : ∀ y, q y * (X y)ᴴ = (X y)ᴴ := by
    intro y
    simpa only [conjTranspose_mul, (hq.pos y).isHermitian.eq] using
      congrArg Matrix.conjTranspose (hr y)
  simpa only [← conjTranspose_sum, conjTranspose_conjTranspose] using
    gram_sum hq (fun y => (X y)ᴴ) h

theorem assembled_contraction {q : Y → M} (hq : Partition q) (X : Y → M)
    (hl : ∀ y, q y * X y = X y) (hr : ∀ y, X y * q y = X y)
    (hp : ∀ y, (q y - (X y)ᴴ * X y).PosSemidef)
    (hq' : ∀ y, (q y - X y * (X y)ᴴ).PosSemidef) :
    (1 - (∑ y, X y)ᴴ * (∑ y, X y)).PosSemidef ∧
      (1 - (∑ y, X y) * (∑ y, X y)ᴴ).PosSemidef := by
  constructor
  · rw [gram_sum hq X hl, ← hq.sum_eq, ← sum_sub_distrib]
    exact posSemidef_sum _ (fun y _ => hp y)
  · rw [cogram_sum hq X hr, ← hq.sum_eq, ← sum_sub_distrib]
    exact posSemidef_sum _ (fun y _ => hq' y)

theorem assembled_unitary {q : Y → M} (hq : Partition q) (v : ∀ y, CornerUnitary (q y)) :
    (∑ y, (v y).val) ∈ unitary M := by
  have hl := gram_sum hq (fun y => (v y).val) (fun y => (v y).left)
  have hr := cogram_sum hq (fun y => (v y).val) (fun y => (v y).right)
  simp_rw [fun y => (v y).gram, hq.sum_eq] at hl
  simp_rw [fun y => (v y).cogram, hq.sum_eq] at hr
  exact ⟨hl, hr⟩

/-- The sign-twisted local test is still a single contraction; no
dependence on the number or dimensions of its blocks occurs. -/
theorem assembled_signed_contraction {q : Y → M} (hq : Partition q) (X : Y → M)
    (hl : ∀ y, q y * X y = X y) (hr : ∀ y, X y * q y = X y)
    (hp : ∀ y, (q y - (X y)ᴴ * X y).PosSemidef)
    (hq' : ∀ y, (q y - X y * (X y)ᴴ).PosSemidef) (σ : Y → ℝ)
    (hσ : ∀ y, σ y ^ 2 ≤ 1) :
    (1 - (∑ y, σ y • X y)ᴴ * (∑ y, σ y • X y)).PosSemidef ∧
      (1 - (∑ y, σ y • X y) * (∑ y, σ y • X y)ᴴ).PosSemidef := by
  apply assembled_contraction hq
  · simp [hl]
  · simp [hr]
  · intro y
    have he :
        q y - (σ y • X y)ᴴ * (σ y • X y) =
          (q y - (X y)ᴴ * X y) + (1 - σ y ^ 2) • ((X y)ᴴ * X y) := by
      simp only [conjTranspose_smul, star_trivial, mul_smul_comm, smul_mul_assoc, smul_smul,
        sub_smul, one_smul, pow_two]
      abel
    rw [he]
    exact (hp y).add ((posSemidef_conjTranspose_mul_self (X y)).smul (sub_nonneg.mpr (hσ y)))
  · intro y
    have he :
        q y - (σ y • X y) * (σ y • X y)ᴴ =
          (q y - X y * (X y)ᴴ) + (1 - σ y ^ 2) • (X y * (X y)ᴴ) := by
      simp only [conjTranspose_smul, star_trivial, mul_smul_comm, smul_mul_assoc, smul_smul,
        sub_smul, one_smul, pow_two]
      abel
    rw [he]
    exact (hq' y).add ((posSemidef_self_mul_conjTranspose (X y)).smul (sub_nonneg.mpr (hσ y)))

end Papers.LowTotalDegree.BCSHalting.BlockDiagonalContractions
