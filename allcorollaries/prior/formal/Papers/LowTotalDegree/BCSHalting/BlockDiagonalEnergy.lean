module
public import Papers.LowTotalDegree.BCSHalting.BlockDiagonalContractions
import Mathlib.Tactic

/-! Exact Frobenius energy decomposition and blockwise tested
contractions for localization in §6. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BlockDiagonalEnergy
open Matrix Finset PolarCornerError UniformWordProjections UniformWordSigns UniformWordMatrix
open BlockDiagonalContractions CornerWordTransport Cslib.BitString
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius
variable {n Y : Type} [Fintype n] [DecidableEq n] [Fintype Y]
local notation "M" => Matrix n n ℂ

theorem trace_cross_zero {q : Y → M} (hq : Partition q) (X : Y → M)
    (hr : ∀ y, X y * q y = X y) (i j : Y) (hij : i ≠ j) :
    ((X i)ᴴ * X j).trace = 0 := by
  have hh : q i * (X i)ᴴ = (X i)ᴴ := by
    simpa only [conjTranspose_mul, (hq.pos i).isHermitian.eq] using
      congrArg Matrix.conjTranspose (hr i)
  calc
    _ = (q i * (X i)ᴴ * (X j * q j)).trace := by rw [hh, hr]
    _ = (q j * q i * (X i)ᴴ * X j).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (q j)]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hq.orth j i (Ne.symm hij), zero_mul, zero_mul, trace_zero]

theorem energy_sum {q : Y → M} (hq : Partition q) (X : Y → M)
    (hr : ∀ y, X y * q y = X y) :
    ‖∑ y, X y‖ ^ 2 = ∑ y, ‖X y‖ ^ 2 := by
  classical
  simp only [norm_sq_gram, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single_of_mem y (mem_univ _)]
  intro z _ hz
  rw [trace_cross_zero hq X hr z y hz, Complex.zero_re]

theorem block_polar_error_sq (U : unitary M) {q : Y → M} (hq : Partition q)
    (v : ∀ y, CornerUnitary (q y)) :
    ‖(U : M) - ∑ y, (v y).val‖ ^ 2 = ∑ y, ‖(U : M) * q y - (v y).val‖ ^ 2 := by
  have he : (U : M) - ∑ y, (v y).val = ∑ y, ((U : M) * q y - (v y).val) := by
    rw [sum_sub_distrib, ← Matrix.mul_sum, hq.sum_eq, mul_one]
  rw [he]
  exact energy_sum hq _ (fun y => by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hq.idem, (v y).right])

theorem arbitrary_corner_words {G S : Type} [Fintype G] [Fintype S] {q : Y → M}
    (hq : Partition q) (U : G → M) (V : S → M) (C β : ℝ)
    (h : ∀ g X, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ‖derivative (U g) X‖ ^ 2 ≤ C * (∑ s, ‖derivative (V s) X‖ ^ 2) + β)
    (pick : Y → G) (X : Y → M)
    (hl : ∀ y, q y * X y = X y) (hr : ∀ y, X y * q y = X y)
    (hpl : ∀ y, (q y - (X y)ᴴ * X y).PosSemidef)
    (hpr : ∀ y, (q y - X y * (X y)ᴴ).PosSemidef) :
    (∑ y, ‖derivative (U (pick y)) (X y)‖ ^ 2) ≤
      C * (∑ s, ∑ y, ‖derivative (V s) (X y)‖ ^ 2) + (Fintype.card G : ℝ) * β := by
  classical
  apply UniformWordSigns.worst_word_bound X pick (fun g => derivative (U g))
    (fun s => derivative (V s)) C β
  intro g σ
  let r (y : Y) := if pick y = g then signVal (σ y) else 0
  have he : selectedSum X pick g σ = ∑ y, r y • X y := by
    unfold selectedSum
    apply sum_congr rfl
    intro y _
    by_cases he : pick y = g <;> simp [r, he]
  rw [he]
  have hh (y : Y) : r y ^ 2 ≤ 1 := by
    by_cases he : pick y = g <;> simp [r, he, signVal_sq]
  obtain ⟨ha, hb⟩ := assembled_signed_contraction hq X hl hr hpl hpr r hh
  exact h g _ ha hb

end Papers.LowTotalDegree.BCSHalting.BlockDiagonalEnergy
