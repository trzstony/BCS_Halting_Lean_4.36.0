module

public import Papers.LowTotalDegree.BCSHalting.CheckMassLoss
import Mathlib.Tactic

/-! Quantitative envelope bounds for the current weighted proof of main.tex. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting
open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N A Q : Type*} [Fintype N] [DecidableEq N] [Fintype A]

/-- The unused trace of the state-preserving check is bounded by the envelope trace increase. -/
theorem adjusted_trace_loss (K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    (hK1 : ∑ a, K a * K a = 1) {X : Matrix N N ℂ} (hX : X.PosDef) :
    ((1 - ∑ a, (stateCheckFactor K X a)ᴴ * stateCheckFactor K X a) *
      (X * X)).trace.re ≤ (checkEnvelope K (X * X) - X * X).trace.re := by
  let ρ := X * X
  let H := checkEnvelope K ρ
  let J := checkChannel K ρ
  let R := (CFC.sqrt H)⁻¹
  let T := ∑ a, (stateCheckFactor K X a)ᴴ * stateCheckFactor K X a
  have hρ : ρ.PosDef := by
    simpa only [ρ, hX.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hR : R.IsHermitian := (CFC.sqrt_nonneg H).posSemidef.inv.isHermitian
  have he (a : A) : (stateCheckFactor K X a)ᴴ * stateCheckFactor K X a =
      R * (K a * ρ * K a) * R := by
    change (X * K a * R)ᴴ * (X * K a * R) = _
    simp only [ρ, Matrix.conjTranspose_mul, hR.eq, hX.isHermitian.eq, (hK a).eq, Matrix.mul_assoc]
  have hT : T = R * J * R := by
    simp only [T, J, checkChannel, he, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have htrace : (T * H).trace = J.trace := calc
    _ = (R * (J * (R * H))).trace := by rw [hT]; simp only [Matrix.mul_assoc]
    _ = ((J * (R * H)) * R).trace := Matrix.trace_mul_comm _ _
    _ = (J * (R * H * R)).trace := by rw [Matrix.mul_assoc J]
    _ = _ := by rw [inverse_root_sandwich (checkEnvelope_posDef K hρ), Matrix.mul_one]
  have hchan : J.trace = ρ.trace := by
    have h (a : A) : (K a * ρ * K a).trace = (ρ * (K a * K a)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (K a), Matrix.mul_assoc]
    simp only [J, checkChannel, Matrix.trace_sum, h]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hK1, Matrix.mul_one]
  have hle := Comparison.re_trace_mul_nonneg (stateCheckFactor_gram_cap K hK hX)
    (checkEnvelope_state K ρ)
  change 0 ≤ ((1 - T) * (H - ρ)).trace.re at hle
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hle
  change ((1 - T) * ρ).trace.re ≤ (H - ρ).trace.re
  refine (sub_nonneg.mp hle).trans_eq ?_
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htrace, hchan]

variable [Fintype Q]

/-- The trace cost of the common envelope, combined with M4, yields the
paper's bound on the aggregate change of square-root factors. -/
theorem stateCheck_small_change_4096
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).PosSemidef)
    (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8) :
    √(∑ x, p x * ∑ a, rectSquare
        ((stateCheckFactor (fun a => CFC.sqrt (M x a)) X a - CFC.sqrt (M x a)) * X)) ≤
      2 * (1 / 4096 : ℝ) ^ 2 := by
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by
    simpa only [K, CFC.sqrt_mul_sqrt_self _ (hM x _).nonneg] using hM1 x
  have hc := block_sqrt_commutator_budget p hp1 hp M hM hM1 hX.isHermitian
  let c := ∑ x, p x * ∑ a, rectSquare (K x a * X - X * K x a)
  have hc' : c ≤ 2 * (1 / 4096 : ℝ) ^ 8 :=
    (show c ≤ 2 * blockDefect p M X from hc).trans (by linarith)
  have hcr : √c ≤ (3 / 2 : ℝ) * (1 / 4096 : ℝ) ^ 4 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
    exact hc'.trans (by norm_num)
  have henv := checkEnvelope_weighted_cost p hp hp1 K hK hK1 hX.isHermitian ht
  have henv' : √(∑ x, p x * (checkEnvelope (K x) (X * X) - X * X).trace.re) ≤
      (7 / 4 : ℝ) * (1 / 4096 : ℝ) ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · change _ ≤ 2 * √c at henv
      calc
        _ ≤ 2 * √c := henv
        _ ≤ 2 * ((3 / 2 : ℝ) * (1 / 4096 : ℝ) ^ 4) := by linarith
        _ ≤ _ := by norm_num
  exact (stateCheck_factor_change p hp K hK hX).trans
    ((add_le_add henv' hcr).trans (by norm_num))


end Papers.LowTotalDegree.BCSHalting
