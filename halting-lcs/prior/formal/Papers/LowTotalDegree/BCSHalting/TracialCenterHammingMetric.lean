module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignClosed
public import Papers.LowTotalDegree.BCSHalting.TracialCenterHamming
import Mathlib.Tactic

/-! The manuscript's Hamming sign metric is a genuine complete metric
on the actual internal sign group. Its distance is one quarter of the
squared distance in the completed tracial Hilbert space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterHammingMetric

open Filter Topology UniformSpace CenterSignRounding TracialMatrixQuotient
open TracialHilbertAction TracialSignIndicators TracialCenterInvariantL2
open TracialCenterCodeSeparation TracialCenterHamming TracialCenterSignClosed
open scoped InnerProductSpace

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "el" => signElement dim Ω Z
local notation "sv" => signVector dim Ω Z

set_option maxHeartbeats 900000 in
-- Elaborate the scalar structure of the noncommutative quotient.
theorem hamming_eq_sq (a b : Signs dim Ω Z) :
    hamming dim Ω Z a b = ‖sv a - sv b‖ ^ 2 / 4 := by
  have hComm : el a * el b = el b * el a := by
    rw [← signElement_mul, ← signElement_mul, mul_comm a b]
  have hAlg : star (el a - el b) * (el a - el b) =
      (4 : ℂ) • negative dim Ω (el (a * b)) := by
    rw [star_sub, signElement_star, signElement_star, signElement_mul]
    unfold negative
    rw [smul_smul, show (4 : ℂ) * (1 / 2) = 2 by norm_num, two_smul]
    rw [sub_mul, mul_sub (el a), mul_sub (el b), signElement_self, signElement_self, ← hComm]
    abel
  have hLift : sv a - sv b = coeL2 dim Ω (el a - el b) :=
    (Completion.coe_sub (el a) (el b)).symm
  rw [hLift, ← @inner_self_eq_norm_sq ℂ, inner_lift, hAlg, TracialHilbertCore.trace_smul]
  change (TracialLimitFunctional.traceFun dim Ω (negative dim Ω (el (a * b)))).re = _
  rw [RCLike.re_to_complex, Complex.mul_re]
  norm_num

@[instance_reducible]
def hammingMetric (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) : MetricSpace (Signs dim Ω Z) where
  dist := hamming dim Ω Z
  dist_self a := by rw [hamming_eq_sq, sub_self, norm_zero]; norm_num
  dist_comm := hamming_comm dim Ω Z
  dist_triangle := hamming_triangle dim Ω Z hd
  eq_of_dist_eq_zero := by
    intro a b h
    rw [hamming_eq_sq] at h
    have hN : ‖sv a - sv b‖ = 0 := by
      have h0 : ‖sv a - sv b‖ ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.mp h0
    apply signElement_injective dim Ω Z
    exact Completion.coe_injective (E dim Ω) (sub_eq_zero.mp (norm_eq_zero.mp hN))

theorem complete_hamming (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (hΩ : (Ω : Filter ℕ) ≤ atTop) :
    @CompleteSpace (Signs dim Ω Z) (hammingMetric dim Ω Z hd).toUniformSpace := by
  let _ : MetricSpace (Signs dim Ω Z) := hammingMetric dim Ω Z hd
  apply Metric.complete_of_cauchySeq_tendsto
  intro seq hSeq
  have hC : CauchySeq (sv ∘ seq) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hSeq (ε ^ 2 / 4) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn m hm
    have h := hN n hn m hm
    change hamming dim Ω Z (seq n) (seq m) < _ at h
    rw [hamming_eq_sq] at h
    change dist (sv (seq n)) (sv (seq m)) < ε
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by linarith)
  obtain ⟨s, hs⟩ := exists_sign_limit dim Ω Z hΩ seq hC
  refine ⟨s, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs (2 * Real.sqrt ε)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr hε))
  refine ⟨N, ?_⟩
  intro n hn
  have h := hN n hn
  change dist (sv (seq n)) (sv s) < _ at h
  rw [dist_eq_norm] at h
  change hamming dim Ω Z (seq n) s < ε
  rw [hamming_eq_sq]
  have hSq := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).2 h
  rw [mul_pow, Real.sq_sqrt hε.le] at hSq
  linarith

end Papers.LowTotalDegree.BCSHalting.TracialCenterHammingMetric
