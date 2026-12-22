module

public import Papers.LowTotalDegree.RevisedTensor.WeightedSupport
import Mathlib.Tactic

/-! Defect bounds during the partial-table extraction of Section 4. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N Q A : Type*} [Fintype N] [Fintype Q] [Fintype A]

open scoped Classical in
theorem blockDefect_triangle [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (X Y : Matrix N N ℂ) :
    √(blockDefect p M (X + Y)) ≤ √(blockDefect p M X) + √(blockDefect p M Y) := by
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  have hK (x : Q) (a : A) : (K x a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  let F (W : Matrix N N ℂ) (x : Q) (ab : A × A) :=
    if ab.1 = ab.2 then 0 else K x ab.1 * W * K x ab.2
  have hF (x : Q) (ab : A × A) : F (X + Y) x ab = F X x ab + F Y x ab := by
    by_cases h : ab.1 = ab.2
    · simp [F, h]
    · simp [F, h, Matrix.mul_add, Matrix.add_mul]
  have he (W : Matrix N N ℂ) :
      blockDefect p M W = ∑ x, p x * ∑ ab : A × A, rectSquare (F W x ab) := by
    rw [blockDefect_off_diagonal p hp1 M K hK hsq (fun x => (hM x).2) W]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => congrArg (p x * ·) (sum_congr rfl fun a _ => ?_)
    rw [← sum_erase_add _ _ (mem_univ a)]
    have hz : rectSquare (F W x (a, a)) = 0 := by simp [F, rectSquare]
    rw [hz, add_zero]
    refine sum_congr rfl fun b hb => ?_
    have hn : a ≠ b := Ne.symm (ne_of_mem_erase hb)
    simp only [F, hn, ite_false, hsSquare, rectSquare]
  rw [he, he, he]
  simpa only [hF] using rectSquare_weighted_triangle p hp (F X) (F Y)

open scoped Classical in
theorem residual_defect_budget [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {X σ : Matrix N N ℂ} (hX : X.PosSemidef) (ht : (X * X).trace.re = 1)
    (hσ : σ.PosSemidef) (hH : (X * X - σ).PosSemidef)
    (hm : σ.trace.re < (1 / 100000 : ℝ) ^ 8 / 16)
    (hδ : blockDefect p M X ≤ (1 / 100000 : ℝ) ^ 8 / 16) :
    let Z := CFC.sqrt (X * X - σ)
    blockDefect p M Z ≤ (1 / 100000 : ℝ) ^ 8 * (Z * Z).trace.re ∧ Z ≠ 0 := by
  let Z := CFC.sqrt (X * X - σ)
  let β : ℝ := (1 / 100000) ^ 8
  have hZ : Z.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hZsq : Z * Z = X * X - σ := CFC.sqrt_mul_sqrt_self _ hH.nonneg
  have hσ' : X * X - Z * Z = σ := by rw [hZsq, sub_sub_cancel]
  have hZt : (Z * Z).trace.re = 1 - σ.trace.re := by
    rw [hZsq, Matrix.trace_sub, Complex.sub_re, ht]
  have hroot := root_change_trace hZ hX (hσ' ▸ hσ)
  rw [hσ'] at hroot
  have hc (x : Q) (a : A) : (CFC.sqrt (M x a)).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : CFC.sqrt (M x a) * CFC.sqrt (M x a) = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hsub := blockDefect_le_mass p hp M (fun x a => CFC.sqrt (M x a)) hc hsq (Z - X)
  have hn := blockDefect_nonneg p hp1 hp M (fun x a => CFC.sqrt (M x a)) hc hsq
    (fun x => (hM x).2) Z
  have htr := blockDefect_triangle p hp hp1 M hM (Z - X) X
  rw [sub_add_cancel] at htr
  have hm' : blockDefect p M (Z - X) ≤ β / 16 :=
    hsub.trans ((show hsSquare (Z - X) ≤ σ.trace.re by
      rw [← neg_sub X Z]
      simpa only [hsSquare, Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg] using hroot).trans
        hm.le)
  have hb : √(blockDefect p M Z) ≤ √(β / 16) + √(β / 16) :=
    htr.trans (add_le_add (Real.sqrt_le_sqrt hm') (Real.sqrt_le_sqrt hδ))
  have hb4 : blockDefect p M Z ≤ β / 4 := by
    have hs := Real.sq_sqrt hn
    have hs' := Real.sq_sqrt (show 0 ≤ β / 16 by norm_num [β])
    nlinarith [Real.sqrt_nonneg (blockDefect p M Z), Real.sqrt_nonneg (β / 16)]
  have htrace : 1 / 4 ≤ (Z * Z).trace.re := by
    rw [hZt]
    have hn' : β / 16 < 3 / 4 := by norm_num [β]
    linarith only [hm, hn']
  change blockDefect p M Z ≤ β * (Z * Z).trace.re ∧ Z ≠ 0
  refine ⟨?_, ?_⟩
  · calc
      blockDefect p M Z ≤ β / 4 := hb4
      _ = β * (1 / 4) := by ring
      _ ≤ β * (Z * Z).trace.re :=
        mul_le_mul_of_nonneg_left htrace (by norm_num [β])
  · intro he
    rw [he, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re] at htrace
    norm_num at htrace

/-- The original point disagreement controls the defect before any extraction. -/
theorem blockDefect_le_original_loss [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (M N' : Q → A → Matrix N N ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hN : ∀ x, Comparison.IsPOVM (N' x)) :
    blockDefect p M X ≤ 2 * ∑ x, p x * Comparison.dsq X (M x) (N' x) := by
  have he (x : Q) (a : A) :
      (X * M x a * X * M x a).trace = (M x a * X * M x a * X).trace := by
    calc
      _ = (X * (M x a * X * M x a)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := Matrix.trace_mul_comm X _
  have hid : blockDefect p M X = ∑ x, p x * Comparison.dsq X (M x) (M x) := by
    simp only [blockDefect, hsSquare, hX.isHermitian.eq, Comparison.dsq, he, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  rw [hid, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Comparison.gram_lemma_self hX (hM x) (hN x)) (hp x)

variable {S G : Type*} [Fintype S] [Fintype G] [Nonempty A]

open scoped Classical in
theorem residual_prediction
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X σ : Matrix N N ℂ} (hX : X.PosSemidef) (ht : (X * X).trace.re = 1)
    (hσ : σ.PosSemidef) (hH : (X * X - σ).PosSemidef)
    (hm : σ.trace.re < (1 / 100000 : ℝ) ^ 8 / 16)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8 / 16) :
    ∃ (u : N → ℂ) (g : Q → A),
      (∃ v : N → ℂ, CFC.sqrt (X * X - σ) *ᵥ v = u) ∧
      realForm (1 : Matrix N N ℂ) u u = 1 ∧
      3 / 4 < ∑ x, law.point x * realForm (M x (g x)) u u := by
  have hd := residual_defect_budget law.point law.point_nonneg law.point_total M hM
    hX ht hσ hH hm hδ
  exact weighted_one_vector law f B hB hcoll M hM havg
    (CFC.sqrt_nonneg _).posSemidef hd.2 hd.1

end Papers.LowTotalDegree.RevisedTensor
