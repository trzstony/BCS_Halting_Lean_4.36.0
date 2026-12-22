module

public import Papers.LowTotalDegree.TupleReseedMetric
import Mathlib.Tactic

/-! Identify the actual original-space outcome vectors with disagreement and
replacement energies. This specializes the conditional variance calculation
to the decoded projective measurements, including mixed states. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd StrategyMatrix DiagonalSampling RevisedTensor
open _root_.Papers.LowTotalDegree.Dilation
open scoped ComplexOrder

variable {A ι κ : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Zmat" => Matrix ι κ ℂ
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "VList" => PiLp 2 (fun _ : A => EuclideanSpace ℂ (ι × κ))
local notation "VState" => PiLp 2 (fun _ : ι × κ => VList)

noncomputable def leftList (Z : Zmat) (M : POVM A ι) : VList :=
  WithLp.toLp 2 (fun a => hs (M.effect a * Z))

noncomputable def rightList (Z : Zmat) (N : POVM A κ) : VList :=
  WithLp.toLp 2 (fun a => hs (Z * (N.effect a)ᵀ))

private theorem exact_gram {N : Type} [Fintype N] [DecidableEq N]
    (M : POVM A N) (hM : IsProjPOVM M) : ∑ a, (M.effect a)ᴴ * M.effect a = 1 := by
  have h (a : A) : (M.effect a)ᴴ * M.effect a = M.effect a := by
    rw [(M.posSemidef a).isHermitian.eq, hM a]
  simp only [h, M.sum_effect]

omit [DecidableEq κ] in
private theorem leftList_norm (Z : Zmat) (M : POVM A ι) (hM : IsProjPOVM M) :
    ‖leftList Z M‖ ^ 2 = rectSquare Z := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ a, ‖hs (M.effect a * Z)‖ ^ 2) = _
  simp only [hs_norm_sq]
  change (∑ a, rectSquare (M.effect a * Z)) = _
  rw [left_gram_collapse, exact_gram M hM, Matrix.mul_one, rectSquare]

omit [DecidableEq ι] in
private theorem rightList_norm (Z : Zmat) (N : POVM A κ) (hN : IsProjPOVM N) :
    ‖rightList Z N‖ ^ 2 = rectSquare Z := by
  have hH (a : A) : ((N.effect a)ᵀ)ᴴ = (N.effect a)ᵀ := (N.posSemidef a).transpose.isHermitian.eq
  have hP (a : A) : (N.effect a)ᵀ * (N.effect a)ᵀ = (N.effect a)ᵀ := by
    rw [← Matrix.transpose_mul, hN a]
  have hsum : ∑ a, ((N.effect a)ᵀ)ᴴ * (N.effect a)ᵀ = 1 := by
    simp only [hH, hP, ← Matrix.transpose_sum, N.sum_effect, Matrix.transpose_one]
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ a, ‖hs (Z * (N.effect a)ᵀ)‖ ^ 2) = _
  simp only [hs_norm_sq]
  change (∑ a, rectSquare (Z * (N.effect a)ᵀ)) = _
  calc
    _ = ∑ a, rectSquare (Z * ((N.effect a)ᵀ)ᴴ) := sum_congr rfl fun a _ => by rw [hH a]
    _ = _ := by rw [right_gram_collapse, hsum, Matrix.mul_one, rectSquare_trace_output]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem vector_inner (Z W : Zmat) : inner ℂ (hs Z) (hs W) = (Zᴴ * W).trace := by
  rw [trace_conjTranspose_mul_eq_dot]
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem left_right_inner (Z : Zmat) (M : POVM A ι) (N : POVM A κ) :
    (inner ℂ (leftList Z M) (rightList Z N)).re =
      ∑ a, (M.effect a * Z * (N.effect a)ᵀ * Zᴴ).trace.re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  change (inner ℂ (hs (M.effect a * Z)) (hs (Z * (N.effect a)ᵀ))).re = _
  rw [vector_inner, conjTranspose_mul, (M.posSemidef a).isHermitian.eq,
    Matrix.mul_assoc, trace_mul_comm Zᴴ]
  simp only [Matrix.mul_assoc]

theorem projective_vector_disagreement (Z : Zmat) (M : POVM A ι) (N : POVM A κ)
    (hM : IsProjPOVM M) (hN : IsProjPOVM N) :
    ‖leftList Z M - rightList Z N‖ ^ 2 = 2 * pr (hs Z) M N (· ≠ ·) := by
  have hp := rectLoss_eq_pr (hs Z) M N
  rw [coeff_hs] at hp
  rw [@norm_sub_sq ℂ, leftList_norm Z M hM, rightList_norm Z N hN]
  change rectSquare Z - 2 * (inner ℂ (leftList Z M) (rightList Z N)).re + rectSquare Z = _
  rw [left_right_inner, ← hp, rectLoss, rectSquare]
  change _ = 2 * ((Zᴴ * Z).trace.re - ∑ a, (M.effect a * Z * (N.effect a)ᵀ * Zᴴ).trace.re)
  ring

/-- The two outcome vector lists on the square-root columns of a mixed state. -/
noncomputable def densityLeftList {ρ : Density} (hρ : ρ.PosSemidef) (M : POVM A ι) : VState :=
  WithLp.toLp 2 (fun k => leftList (MixedDensity.column hρ k) M)

noncomputable def densityRightList {ρ : Density} (hρ : ρ.PosSemidef) (N : POVM A κ) : VState :=
  WithLp.toLp 2 (fun k => rightList (MixedDensity.column hρ k) N)

theorem density_vector_disagreement {ρ : Density} (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM A κ)
    (hM : IsProjPOVM M) (hN : IsProjPOVM N) :
    ‖densityLeftList hρ M - densityRightList hρ N‖ ^ 2 = 2 * MixedBlock.prob ρ M N (· ≠ ·) := by
  rw [PiLp.norm_sq_eq_of_L2, BCSHalting.RecoveryDistance.prob_eq_columns hρ, mul_sum]
  exact sum_congr rfl fun k _ =>
    projective_vector_disagreement (MixedDensity.column hρ k) M N hM hN

theorem density_left_replacement {ρ : Density} (hρ : ρ.PosSemidef) (M M' : POVM A ι) :
    ‖densityLeftList hρ M' - densityLeftList hρ M‖ ^ 2 =
      ∑ k, answerLeftEnergy (MixedDensity.column hρ k) M M' := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun k _ => ?_
  let Z := MixedDensity.column hρ k
  change ‖leftList Z M' - leftList Z M‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun a _ => ?_
  change ‖hs (M'.effect a * Z) - hs (M.effect a * Z)‖ ^ 2 = _
  rw [← hs_sub, ← Matrix.sub_mul, hs_norm_sq, rectSquare]

theorem density_right_replacement {ρ : Density} (hρ : ρ.PosSemidef) (N N' : POVM A κ) :
    ‖densityRightList hρ N' - densityRightList hρ N‖ ^ 2 =
      ∑ k, answerRightEnergy (MixedDensity.column hρ k) N N' := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun k _ => ?_
  let Z := MixedDensity.column hρ k
  change ‖rightList Z N' - rightList Z N‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun a _ => ?_
  change ‖hs (Z * (N'.effect a)ᵀ) - hs (Z * (N.effect a)ᵀ)‖ ^ 2 = _
  rw [← hs_sub, ← Matrix.mul_sub, hs_norm_sq, rectSquare]

variable {U X : Type} [Fintype U] [Finite X]

/-- The same-player replacement energies after decoding are bounded by four
times the cross-seed disagreement. Both players use the original state. -/
theorem cross_seed_energy {ρ : Density} (hρ : ρ.PosSemidef) (L : U → X)
    (M : U → POVM A ι) (N : U → POVM A κ)
    (hM : ∀ u, IsProjPOVM (M u)) (hN : ∀ u, IsProjPOVM (N u)) :
    let h := avg univ (fun u => avg (seedFiber L (L u)) (fun v =>
      MixedBlock.prob ρ (M v) (N u) (· ≠ ·)))
    (avg univ (fun u => avg (seedFiber L (L u)) (fun v =>
      ∑ k, answerLeftEnergy (MixedDensity.column hρ k) (M u) (M v)))) ≤ 4 * h ∧
    (avg univ (fun u => avg (seedFiber L (L u)) (fun v =>
      ∑ k, answerRightEnergy (MixedDensity.column hρ k) (N u) (N v)))) ≤ 4 * h := by
  let _ : InnerProductSpace ℝ VState := InnerProductSpace.complexToReal
  let p := fun u => densityLeftList hρ (M u)
  let q := fun u => densityRightList hρ (N u)
  let f := fun u v => MixedBlock.prob ρ (M u) (N v) (· ≠ ·)
  have hf (u v : U) : ‖p u - q v‖ ^ 2 = 2 * f u v :=
    density_vector_disagreement hρ _ _ (hM u) (hN v)
  have he (u v : U) : ‖q u - p v‖ ^ 2 = 2 * f v u := by
    rw [norm_sub_rev, hf]
  have hleft (u v : U) : ‖p u - p v‖ ^ 2 =
      ∑ k, answerLeftEnergy (MixedDensity.column hρ k) (M u) (M v) := by
    rw [norm_sub_rev]
    exact density_left_replacement hρ _ _
  have hright (u v : U) : ‖q u - q v‖ ^ 2 =
      ∑ k, answerRightEnergy (MixedDensity.column hρ k) (N u) (N v) := by
    rw [norm_sub_rev]
    exact density_right_replacement hρ _ _
  have hL := seed_pair_variance_independent L p q
  have hR := seed_pair_variance_independent L q p
  simp only [hf, hleft, avg_scale] at hL
  simp only [he, hright, avg_scale] at hR
  rw [seed_pair_exchange L f] at hL
  exact ⟨hL.trans_eq (by ring), hR.trans_eq (by ring)⟩

end Papers.LowTotalDegree.Tuple
