module

public import Papers.LowTotalDegree.BCSHalting.ALTScalarPinchEstimate
public import Papers.LowTotalDegree.BCSHalting.TracialCoordinateTrace
public import Papers.LowTotalDegree.BCSHalting.BlockDiagonalEnergy
import Mathlib.Tactic

/-! The actual scalar expectation lies in the bounded-sequence ring, with the
original uniform multiplier bound. No uniform bound on the number of blocks
is used. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTBoundedScalarPinch

open Matrix Round UniformWordProjections BlockDiagonalEnergy
open ALTCornerGapFrame ALTProjectionThreshold ALTSpectralRankTrace TracialCoordinateTrace
open ALTScalarPinchEstimate TracialMatrixQuotient
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
local notation "M" => Matrix d d ℂ

theorem norm_proj_sq (p : M) (hp : IsProj p) : ‖p‖ ^ 2 = p.rank := by
  rw [frobenius_sq_trace, hp.1, hp.2]
  exact (rank_proj_trace p hp.1 hp.2).symm

theorem scalar_coefficient_bound (p X : M) (hp : IsProj p) (K : ℝ) (hK : 0 ≤ K)
    (h : ‖X * p‖ ≤ K * ‖p‖) :
    ‖(p * X * p).trace / (p.rank : ℂ)‖ ≤ K := by
  by_cases hr : p.rank = 0
  · simp [hr, hK]
  have hr' : 0 < (p.rank : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  obtain ⟨A, hA, hP⟩ := exists_rank_frame p hp
  let Y := p * X * p
  have hL : p * Y = Y := by simp only [Y, ← Matrix.mul_assoc, hp.2]
  have hR : Y * p = Y := by simp only [Y, Matrix.mul_assoc, hp.2]
  have hpY : lift A (pull A Y) = Y := lift_pull_eq A p Y hP hL hR
  have hN : ‖pull A Y‖ = ‖Y‖ := by
    have ht := lift_norm_sq A hA (pull A Y)
    rw [hpY] at ht
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht.ge |>.antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht.le)
  have hT : Y.trace = (pull A Y).trace := by simpa only [hpY] using lift_trace A hA (pull A Y)
  have he : ‖p‖ = Real.sqrt (p.rank : ℝ) := by
    rw [← norm_proj_sq p hp, Real.sqrt_sq (norm_nonneg _)]
  have hpB : ‖Y‖ ≤ K * ‖p‖ := by
    unfold Y
    rw [Matrix.mul_assoc]
    exact (EffectiveConjugationError.left_contraction p (X * p) (by
      rw [hp.1, hp.2]
      exact hp.one_sub.posSemidef)).trans h
  change ‖Y.trace / (p.rank : ℂ)‖ ≤ K
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hr').mpr
  calc
    ‖Y.trace‖ ≤ Real.sqrt (p.rank : ℝ) * ‖Y‖ := by
      rw [hT, ← hN]
      simpa only [Fintype.card_fin] using trace_norm_bound (pull A Y)
    _ ≤ Real.sqrt (p.rank : ℝ) * (K * ‖p‖) :=
      mul_le_mul_of_nonneg_left hpB (Real.sqrt_nonneg _)
    _ = K * (p.rank : ℝ) := by
      rw [he]
      calc
        _ = K * (Real.sqrt (p.rank : ℝ) * Real.sqrt (p.rank : ℝ)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hr'.le]

def complexWeighted (P : J → M) (a : J → ℂ) : M := ∑ j, a j • P j

theorem right_complexWeighted {P : J → M} (hP : Partition P) (a : J → ℂ)
    (K : ℝ) (hK : 0 ≤ K) (ha : ∀ j, ‖a j‖ ≤ K) (Y : M) :
    ‖Y * complexWeighted P a‖ ≤ K * ‖Y‖ := by
  have hY : ∀ j, (Y * P j) * P j = Y * P j := by
    intro j
    rw [Matrix.mul_assoc, hP.idem]
  have hAY : ∀ j, (a j • (Y * P j)) * P j = a j • (Y * P j) := by
    intro j
    rw [smul_mul_assoc, hY]
  have hS : ‖Y‖ ^ 2 = ∑ j, ‖Y * P j‖ ^ 2 := by
    rw [← energy_sum hP _ hY, ← Matrix.mul_sum, hP.sum_eq, Matrix.mul_one]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)),
    complexWeighted, Matrix.mul_sum]
  simp only [mul_smul_comm]
  rw [energy_sum hP _ hAY, mul_pow, hS, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (ha j) 2) (sq_nonneg _)

theorem left_complexWeighted {P : J → M} (hP : Partition P) (a : J → ℂ)
    (K : ℝ) (hK : 0 ≤ K) (ha : ∀ j, ‖a j‖ ≤ K) (Y : M) :
    ‖complexWeighted P a * Y‖ ≤ K * ‖Y‖ := by
  have h : (complexWeighted P a)ᴴ = complexWeighted P (fun j => star (a j)) := by
    simp only [complexWeighted, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      fun j => (hP.pos j).isHermitian.eq]
  have hr := right_complexWeighted hP (fun j => star (a j)) K hK
    (fun j => by simpa only [norm_star] using ha j) Yᴴ
  rw [← h, ← Matrix.conjTranspose_mul] at hr
  simpa only [Matrix.frobenius_norm_conjTranspose] using hr

variable {ι : Type} (dim : ι → ℕ) {I : ι → Type} [∀ i, Fintype (I i)]
variable (P : ∀ i, I i → TracialMatrixQuotient.M dim i)

theorem scalarPinch_bounded (hP : ∀ i, Partition (P i)) (X : BSeq dim) :
    Bounded dim (fun i => scalarPinch (P i) (X.val i)) := by
  obtain ⟨K, hK, hX⟩ := X.property
  refine ⟨K, hK, fun i Y => ?_⟩
  let a (j : I i) : ℂ := ((P i j) * X.val i * (P i j)).trace / (P i j).rank
  have ha (j : I i) : ‖a j‖ ≤ K :=
    scalar_coefficient_bound _ _ ⟨((hP i).pos j).isHermitian.eq, (hP i).idem j⟩
      K hK (hX i (P i j)).1
  exact ⟨left_complexWeighted (hP i) a K hK ha Y, right_complexWeighted (hP i) a K hK ha Y⟩

def scalarLift (hP : ∀ i, Partition (P i)) (X : BSeq dim) : BSeq dim :=
  ⟨fun i => scalarPinch (P i) (X.val i), scalarPinch_bounded dim P hP X⟩

end Papers.LowTotalDegree.BCSHalting.ALTBoundedScalarPinch
