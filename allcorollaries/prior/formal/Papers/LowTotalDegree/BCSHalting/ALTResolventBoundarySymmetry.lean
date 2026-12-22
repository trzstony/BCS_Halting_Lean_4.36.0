module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventContinuity
import Mathlib.Tactic

/-! ALT Lemma 3.2 for a genuine symmetry, with an explicit absolute
constant. The proof integrates and telescopes the trace potential. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventBoundarySymmetry

open Matrix Finset MeasureTheory intervalIntegral Set
open ALTPositiveResolventSteps ALTResolventPotential ALTResolventPotentialDerivative
open ALTResolventContinuity ALTResolventDifferentialBound ALTResolventShortInterval
open ALTResolventIntegration
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder
local notation "rslv" => ALTPositiveResolventSteps.resolvent

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "comm" => ALTResolventAlgebra.commutator

def prefixSum (F : ℕ → Mat) (i : ℕ) : Mat := ∑ j ∈ Finset.range i, F j

omit [Fintype n] [DecidableEq n] in
theorem prefixSum_pos (F : ℕ → Mat) (hF : ∀ i, (F i).PosSemidef) (i : ℕ) :
    (prefixSum F i).PosSemidef := Matrix.posSemidef_sum _ fun j _ => hF j

omit [Fintype n] in
theorem affine_join (lam : ℝ) (F : ℕ → Mat) (i : ℕ) :
    ALTResolventDerivative.affine lam (prefixSum F i) (F i) 1 =
      ALTResolventDerivative.affine lam (prefixSum F (i + 1)) (F (i + 1)) 0 := by
  simp only [ALTResolventDerivative.affine, prefixSum, Finset.sum_range_succ, one_smul, zero_smul,
    add_zero, add_assoc]

theorem potential_join (lam : ℝ) (F : ℕ → Mat) (u : Mat) (i : ℕ) :
    potential lam (prefixSum F i) (F i) u 1 =
      potential lam (prefixSum F (i + 1)) (F (i + 1)) u 0 := by
  simp only [potential, ALTResolventDerivative.resolvent, affine_join]

theorem potential_start (lam : ℝ) (hL : 0 < lam) (F : ℕ → Mat) (u : Mat)
    (hu₂ : u * u = 1) : potential lam (prefixSum F 0) (F 0) u 0 = 0 := by
  have hA : ALTResolventDerivative.affine lam (prefixSum F 0) (F 0) 0 = lam • (1 : Mat) := by
    simp only [ALTResolventDerivative.affine, prefixSum, Finset.range_zero, Finset.sum_empty,
      zero_smul, add_zero]
  have hD : ALTResolventDerivative.resolvent lam (prefixSum F 0) (F 0) 0 = lam⁻¹ • (1 : Mat) := by
    rw [resolvent_path_eq]
    simp only [prefixSum, Finset.range_zero, Finset.sum_empty, zero_smul, add_zero,
      resolvent_zero _ hL]
  unfold potential
  rw [hA, hD, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul,
    inv_mul_cancel₀ hL.ne', one_smul, hu₂, Matrix.trace_one, Complex.natCast_re, sub_self]

theorem potential_finish_nonneg (lam : ℝ) (hL : 0 < lam) (F : ℕ → Mat)
    (hF : ∀ i, (F i).PosSemidef) (u : Mat) (hu : uᴴ = u) (hu₂ : u * u = 1) (i : ℕ) :
    0 ≤ potential lam (prefixSum F i) (F i) u 0 := by
  have hA : ALTResolventDerivative.affine lam (prefixSum F i) (F i) 0 =
      shift lam (prefixSum F i) := by
    simp only [ALTResolventDerivative.affine, shift, zero_smul, add_zero]
  have hD : ALTResolventDerivative.resolvent lam (prefixSum F i) (F i) 0 =
      rslv lam (prefixSum F i) := by
    rw [resolvent_path_eq, zero_smul, add_zero]
  have hp := prefixSum_pos F hF i
  simp only [potential, hA, hD]
  exact potential_nonneg _ _ _ (shift_posDef lam hL _ hp).isHermitian.eq hu hu₂
    (mul_resolvent lam hL _ hp) (resolvent_mul lam hL _ hp)
    (Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg lam hL _ hp))

theorem boundary_symmetry (lam : ℝ) (hL : 0 < lam) (hL' : lam ≤ 1) (m : ℕ)
    (F : ℕ → Mat) (hF : ∀ i, (F i).PosSemidef) (hF₂ : ∀ i, F i * F i = F i)
    (u : Mat) (hu : uᴴ = u) (hu₂ : u * u = 1) :
    (∑ i ∈ Finset.range m, ‖comm u (rslv lam (prefixSum F i)) * F i‖ ^ 2) ≤
      (146 / lam ^ 3) * ∑ i ∈ Finset.range m, ‖comm u (F i)‖ ^ 2 := by
  let H (i : ℕ) := potential lam (prefixSum F i) (F i) u
  let D (i : ℕ) := potentialDrift lam (prefixSum F i) (F i) u
  let z (i : ℕ) := zNorm lam (prefixSum F i) (F i) u
  let ε (i : ℕ) := errorNorm u (F i)
  have hcoeff (i : ℕ) : lam⁻¹ * (√(2 : ℝ) * ε i) ^ 2 = (2 / lam) * ε i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hI (i : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => z i t ^ 2) volume a b :=
    zNorm_intervalIntegrable_sq lam hL _ _ u (prefixSum_pos F hF i) (hF i) a b ha hab
  have hLarge := integral_energy_budget lam hL m H D z (fun i => √(2 : ℝ) * ε i)
    (fun i _ => potential_join lam F u i) (potential_start lam hL F u hu₂)
    (potential_finish_nonneg lam hL F hF u hu hu₂ m)
    (fun i _ => potential_continuousOn lam hL _ _ u (prefixSum_pos F hF i) (hF i))
    (fun i _ t ht => potential_hasDerivAt_of_psd lam hL _ _ u
      (prefixSum_pos F hF i) (hF i) t ht.1.le)
    (fun i _ => drift_intervalIntegrable lam hL _ _ u (prefixSum_pos F hF i) (hF i))
    (fun i _ => hI i 0 1 le_rfl zero_le_one)
    (fun i _ t ht => by
      rw [hcoeff]
      exact drift_le lam hL _ _ u (prefixSum_pos F hF i) (hF i) (hF₂ i) hu hu₂ t ht.1.le)
  have hLarge' : (∑ i ∈ Finset.range m, ∫ t in (0 : ℝ)..1, z i t ^ 2) ≤
      4 * (lam ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ε i ^ 2) := by
    simp only [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), ← Finset.mul_sum] at hLarge
    convert hLarge using 1
    ring
  have hCut (i : ℕ) : (∫ t in (0 : ℝ)..(lam / 2), z i t ^ 2) ≤
      ∫ t in (0 : ℝ)..1, z i t ^ 2 := by
    have hJ := integral_add_adjacent_intervals (hI i 0 (lam / 2) le_rfl (by positivity))
      (hI i (lam / 2) 1 (by positivity) (by linarith))
    have hpos := integral_nonneg_of_forall (μ := volume) (by linarith : lam / 2 ≤ 1)
      (fun t => sq_nonneg (z i t))
    linarith
  have hSmall (i : ℕ) : z i 0 ^ 2 ≤
      (36 / lam) * (∫ t in (0 : ℝ)..1, z i t ^ 2) + 2 * (lam ^ 2)⁻¹ * ε i ^ 2 := by
    have h := short_interval_squared lam (z i 0) (ε i) hL (norm_nonneg _) (norm_nonneg _) (z i)
      (fun t _ => norm_nonneg _) (hI i 0 _ le_rfl (by positivity))
      (fun t ht => initial_slice_short_interval lam hL _ _ u (prefixSum_pos F hF i) (hF i) (hF₂ i)
        t ht.1 ht.2)
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hCut i) (by positivity : 0 ≤ 36 / lam)) le_rfl)
  have hSum := Finset.sum_le_sum (s := Finset.range m) (fun i _ => hSmall i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  have hE : 0 ≤ (∑ i ∈ Finset.range m, ε i ^ 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hscalar : (36 / lam) * (4 * (lam ^ 2)⁻¹) + 2 * (lam ^ 2)⁻¹ ≤ 146 / lam ^ 3 := by
    have he : (36 / lam) * (4 * (lam ^ 2)⁻¹) + 2 * (lam ^ 2)⁻¹ =
        (144 + 2 * lam) / lam ^ 3 := by field_simp; ring
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hEnd : (∑ i ∈ Finset.range m, z i 0 ^ 2) ≤
      (146 / lam ^ 3) * ∑ i ∈ Finset.range m, ε i ^ 2 := by
    refine hSum.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hLarge' (by positivity : 0 ≤ 36 / lam)) le_rfl).trans ?_)
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right hscalar hE
  simpa only [z, ε, zNorm, errorNorm, resolvent_path_eq, zero_smul, add_zero] using hEnd

end Papers.LowTotalDegree.BCSHalting.ALTResolventBoundarySymmetry
