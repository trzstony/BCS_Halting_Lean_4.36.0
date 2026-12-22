module

public import Papers.LowTotalDegree.BCSHalting.ALTRectangularPartialBridge
public import Papers.LowTotalDegree.BCSHalting.ALTTransitivityRankArithmetic
public import Papers.LowTotalDegree.BCSHalting.ALTActualHighEnergy
import Mathlib.Tactic

/-! The product of two supported high-mode bridges cannot lie in a
low-only rectangle: its Frobenius mass is large and its smoothing
residual is small. This is the quantitative transitivity step of ALT. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualHighTransitivity

open Matrix Round ALTMatrixSmoothing ALTActualPowerProductEnergy ALTTransitivityRankArithmetic
open ALTRectangularPartialBridge
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

set_option maxHeartbeats 700000 in
-- Elaborate the common maximum rank through all three physical projections.
theorem high_bridge_transitivity (U : k → unitary M) (N : ℕ)
    (p q t : M) (hq : IsProj q) (A : Bridge p q) (B : Bridge q t)
    (hRank : 0 < p.rank) (ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 65536)
    (hAB : (1 - 3 * ρ) * (((max p.rank q.rank : ℕ) : ℝ)) ≤ ((min p.rank q.rank : ℕ) : ℝ))
    (hBC : (1 - 3 * ρ) * (((max q.rank t.rank : ℕ) : ℝ)) ≤ ((min q.rank t.rank : ℕ) : ℝ))
    (hEA : √(dissipation (transition U ^ N) A.val) ≤
      7 * √ρ * √(((max p.rank q.rank : ℕ) : ℝ)))
    (hEB : √(dissipation (transition U ^ N) B.val) ≤
      7 * √ρ * √(((max q.rank t.rank : ℕ) : ℝ))) :
    ¬∀ X : M, p * X = X → X * t = X → ‖(transition U ^ N) X‖ ≤ ρ * ‖X‖ := by
  intro hLow
  let a : ℝ := p.rank
  let b : ℝ := q.rank
  let c : ℝ := t.rank
  let L := max (max a b) c
  let r := √ρ
  let s := √L
  let F := transition U ^ N
  let W := A.val * B.val
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hRank
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hL : 0 < L := ha.trans_le ((le_max_left a b).trans (le_max_left (max a b) c))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 < s := Real.sqrt_pos.mpr hL
  have hS : s ^ 2 = L := Real.sq_sqrt hL.le
  have hAB' : (1 - 3 * ρ) * max a b ≤ min a b := by
    simpa only [a, b, Nat.cast_max, Nat.cast_min] using hAB
  have hBC' : (1 - 3 * ρ) * max b c ≤ min b c := by
    simpa only [b, c, Nat.cast_max, Nat.cast_min] using hBC
  have hSmall' : ρ ≤ 1 / 8 := by linarith
  obtain ⟨hminA, hminB⟩ := near_ranks_three a b c ρ ha.le hb hc hρ hSmall' hAB' hBC'
  have hO : min a b + min b c - b ≤ ‖W‖ ^ 2 := by
    simpa only [W, a, b, c, Nat.cast_min] using bridge_product_overlap p q t hq A B
  have hbL : b ≤ L := (le_max_right a b).trans (le_max_left _ _)
  have hWlarge : s / 2 ≤ ‖W‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [div_pow, hS, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have h1 : L / 4 ≤ (1 - 12 * ρ) * L := by
      have h2 : (1 / 4 : ℝ) ≤ 1 - 12 * ρ := by linarith
      linarith only [mul_le_mul_of_nonneg_right h2 hL.le]
    linarith only [h1, hO, hbL, hminA, hminB]
  have hWL : p * W = W := by dsimp only [W]; rw [← Matrix.mul_assoc, A.left]
  have hWR : W * t = W := by dsimp only [W]; rw [Matrix.mul_assoc, B.right]
  have hLow' : ‖F W‖ ≤ ρ * ‖W‖ := hLow W hWL hWR
  have hLowResid : (1 - ρ) * ‖W‖ ≤ ‖F W - W‖ := by
    have h : ‖W‖ ≤ ‖F W - W‖ + ‖F W‖ := by
      calc
        ‖W‖ = ‖(W - F W) + F W‖ := by rw [sub_add_cancel]
        _ ≤ ‖W - F W‖ + ‖F W‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev W (F W)]
    linarith only [h, hLow']
  have hmaxAB : max a b ≤ L := le_max_left _ _
  have hmaxBC : max b c ≤ L := max_le hbL (le_max_right _ _)
  have hEA' : √(dissipation F A.val) ≤ 7 * r * s := by
    exact hEA.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
      simpa only [Nat.cast_max] using hmaxAB)) (by positivity))
  have hEB' : √(dissipation F B.val) ≤ 7 * r * s := by
    exact hEB.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
      simpa only [Nat.cast_max] using hmaxBC)) (by positivity))
  have hResid : ‖F W - W‖ ≤ 28 * r * s := by
    have h := actual_power_product_residual U N A.val B.val A.contraction B.contraction
    change ‖F W - W‖ ≤ _ at h
    refine h.trans ?_
    calc
      _ ≤ 2 * (7 * r * s + 7 * r * s) := mul_le_mul
        (by rw [Real.sqrt_le_iff]; norm_num) (add_le_add hEA' hEB') (by positivity) (by norm_num)
      _ = _ := by ring
  have hr' : r ≤ 1 / 256 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact hSmall⟩
  have hlower : s / 4 ≤ ‖F W - W‖ := by
    calc
      _ = (1 / 2) * (s / 2) := by ring
      _ ≤ (1 - ρ) * ‖W‖ := mul_le_mul (by linarith) hWlarge (by positivity) (by linarith)
      _ ≤ _ := hLowResid
  have hRatio : (1 / 4 : ℝ) ≤ 28 * r := by
    apply le_of_mul_le_mul_right (a := s) _ hs
    rw [show (1 / 4 : ℝ) * s = s / 4 from by ring]
    exact hlower.trans hResid
  linarith only [hRatio, hr']

end Papers.LowTotalDegree.BCSHalting.ALTActualHighTransitivity
