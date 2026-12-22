module

public import Papers.LowTotalDegree.RevisedTensor.PowerThreshold
import Mathlib.Tactic

/-! Section 5: a complete one-copy table predictor with linear error. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N H Q A S G : Type*} [Fintype Q] [Fintype A] [Fintype N] [Fintype H]
  [Fintype S] [Fintype G] [Nonempty A]

omit [Fintype N] [Fintype H] [Fintype Q] [Fintype S] [Fintype G] [Nonempty A] in
private theorem effect_complement {K : Type*} [DecidableEq K]
    (B : A → Matrix K K ℂ) (hB : Comparison.IsPOVM B) (a : A) :
    (1 - B a).PosSemidef := by
  classical
  rw [← hB.2, ← sum_erase_add _ _ (mem_univ a), add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ fun b _ => hB.1 b

omit [Fintype G] [Nonempty A] in
theorem rectPointLoss_bounds [DecidableEq N] [DecidableEq H]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (B : Q → A → Matrix H H ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hB : ∀ x, Comparison.IsPOVM (B x))
    (Z : Matrix N H ℂ) (ht : (Zᴴ * Z).trace.re = 1) :
    0 ≤ rectPointLoss p M Z B ∧ rectPointLoss p M Z B ≤ 1 := by
  have hb (x : Q) (a : A) : 0 ≤ (Zᴴ * M x a * Z * B x a).trace.re :=
    Comparison.re_trace_mul_nonneg ((hM x |>.1 a).conjTranspose_mul_mul_same Z) (hB x |>.1 a)
  have hle (x : Q) :
      (∑ a, (Zᴴ * M x a * Z * B x a).trace.re) ≤ (Zᴴ * Z).trace.re := by
    calc
      _ ≤ ∑ a, (Zᴴ * M x a * Z).trace.re := by
        refine sum_le_sum fun a _ => ?_
        have h := Comparison.re_trace_mul_nonneg ((hM x |>.1 a).conjTranspose_mul_mul_same Z)
          (effect_complement (B x) (hB x) a)
        change 0 ≤ (Zᴴ * M x a * Z * (1 - B x a)).trace.re at h
        simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, sub_nonneg]
          using h
      _ = _ := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
          (hM x).2, Matrix.mul_one]
  have ht' : (∑ x, p x * ∑ a, (Zᴴ * M x a * Z * B x a).trace.re) ≤ 1 := by
    calc
      _ ≤ ∑ x, p x * (Zᴴ * Z).trace.re :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (hp x)
      _ = _ := by rw [← Finset.sum_mul, hp1, one_mul, ht]
  have hn : 0 ≤ ∑ x, p x * ∑ a, (Zᴴ * M x a * Z * B x a).trace.re :=
    sum_nonneg fun x _ => mul_nonneg (hp x) (sum_nonneg fun a _ => hb x a)
  unfold rectPointLoss
  rw [ht]
  exact ⟨sub_nonneg.mpr ht', sub_le_self _ hn⟩

omit [Fintype S] [Fintype G] [Fintype H] [Nonempty A] in
theorem tableOperator_le_density [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (Z : Matrix N H ℂ) (g : Q → A) :
    (Zᴴ * Z - tableOperator p M Z g).PosSemidef := by
  have h (x : Q) : (Zᴴ * (1 - M x (g x)) * Z).PosSemidef :=
    (effect_complement (M x) (hM x) (g x)).conjTranspose_mul_mul_same Z
  have hs := Matrix.posSemidef_sum univ fun x _ => (h x).smul (hp x)
  change (∑ x, (p x : ℂ) • (Zᴴ * (1 - M x (g x)) * Z)).PosSemidef at hs
  have hh : (∑ x, (p x : ℂ) • (Zᴴ * Z)) = Zᴴ * Z := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hp1, Complex.ofReal_one, one_smul]
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub, Finset.sum_sub_distrib,
    hh, tableOperator] using hs

set_option maxHeartbeats 450000 in
-- Assemble the threshold implication, the attained SDP optimum and the one-power argument.
open scoped Classical in
theorem rect_linear_table_prediction
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s)) (hcoll : law.HasCollision f)
    (M : Q → A → Matrix N N ℂ) (N' : Q → A → Matrix H H ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hN : ∀ x, Comparison.IsPOVM (N' x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (Z : Matrix N H ℂ) (ht : (Zᴴ * Z).trace.re = 1) :
    ∃ P : (Q → A) → Matrix H H ℂ, Comparison.IsPOVM P ∧
      1 - (∑ g, rectTableScore law.point M Z g (P g)) ≤
        tableConstant * rectPointLoss law.point M Z N' := by
  let D := tableOperator law.point M Z
  have hD := tableOperator_psd law.point law.point_nonneg M (fun x a => (hM x).1 a) Z
  obtain ⟨P, Y, hP, hY, hle, hval⟩ := table_optimal_certificate D hD
  have hv : ∑ g, rectTableScore law.point M Z g (P g) = Y.trace.re := by
    simpa only [Complex.re_sum, D, tableOperator_moment] using congrArg Complex.re hval
  have hy0 : 0 ≤ Y.trace.re := (Complex.nonneg_iff.mp hY.trace_nonneg).1
  have hy1 : Y.trace.re ≤ 1 := by
    rw [← ht, ← hval, Complex.re_sum]
    have h := Cslib.Quantum.POVM.sum_trace_mul_le_trace_of_le P D (Zᴴ * Z)
      hP.1 hP.2.le (Matrix.posSemidef_conjTranspose_mul_self Z)
      (fun g => Matrix.le_iff.mpr
        (tableOperator_le_density law.point law.point_nonneg law.point_total M hM Z g))
    simpa only [Complex.re_sum] using Complex.re_le_re h
  obtain ⟨hd0, hd1⟩ := rectPointLoss_bounds law.point law.point_nonneg law.point_total
    M N' hM hN Z ht
  refine ⟨P, hP, ?_⟩
  rw [hv]
  exact error_le_of_power_threshold (sub_nonneg.mpr hy1) (sub_le_self _ hy0)
    hd0 hd1 (fun k _ hk => by
      rw [sub_sub_cancel]
      exact actual_power_threshold law f B hB hcoll M N' hM hN havg Z ht Y hY hle k hk)

end Papers.LowTotalDegree.RevisedTensor
