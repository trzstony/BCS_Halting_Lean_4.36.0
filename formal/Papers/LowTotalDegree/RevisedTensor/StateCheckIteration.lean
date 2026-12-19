module

public import Papers.LowTotalDegree.RevisedTensor.StateCheckCost
public import Papers.LowTotalDegree.RevisedTensor.BlockContraction
import Mathlib.Tactic

/-! Defect and mass comparison for the state-preserving check. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N I Q A : Type*} [Fintype N] [Fintype I] [Fintype Q] [Fintype A]
  [DecidableEq N]

/-- A weighted array viewed by the opposite-answer defect seminorm. -/
noncomputable def arrayDefect (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (U : Q → I → Matrix N N ℂ) : ℝ :=
  ∑ x, p x * ∑ i, blockDefect p M (U x i)

/-- The perturbation cost is at most its ambient Hilbert–Schmidt distance. -/
theorem arrayDefect_change (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hKsq : ∀ x a, K x a * K x a = M x a) (hM : ∀ x, ∑ a, M x a = 1)
    (U V : Q → I → Matrix N N ℂ) :
    √(arrayDefect p M U) ≤ √(arrayDefect p M V) +
      √(∑ x, p x * ∑ i, rectSquare (U x i - V x i)) := by
  classical
  let emb (W : Q → I → Matrix N N ℂ) (xz : Q × Q) (j : I × (A × A)) :=
    if j.2.1 = j.2.2 then (0 : Matrix N N ℂ)
    else K xz.2 j.2.1 * W xz.1 j.1 * K xz.2 j.2.2
  have hrep (W : Q → I → Matrix N N ℂ) :
      arrayDefect p M W =
        ∑ xz : Q × Q, (p xz.1 * p xz.2) * ∑ j, rectSquare (emb W xz j) := by
    simp only [arrayDefect, blockDefect_off_diagonal p hp1 M K hK hKsq hM,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => congrArg (p z * ·) ?_
    refine sum_congr rfl fun a _ => ?_
    have hf : univ.erase a = (univ : Finset A).filter (a ≠ ·) := by
      ext b
      simp [Finset.mem_erase, ne_comm]
    rw [hf, Finset.sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hab : a = b <;> simp [emb, hab, rectSquare, hsSquare, Matrix.mul_assoc]
  let D (x : Q) (i : I) := U x i - V x i
  have hadd (xz : Q × Q) (j : I × (A × A)) :
      emb V xz j + emb D xz j = emb U xz j := by
    by_cases hab : j.2.1 = j.2.2
    · simp [emb, hab]
    · simp only [emb, hab, ite_false, D, Matrix.mul_sub, Matrix.sub_mul]
      abel
  have h := rectSquare_weighted_triangle (fun xz : Q × Q => p xz.1 * p xz.2)
    (fun xz => mul_nonneg (hp _) (hp _)) (emb V) (emb D)
  simp only [hadd, ← hrep] at h
  exact h.trans (add_le_add_right (Real.sqrt_le_sqrt
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => blockDefect_le_mass p hp M K hK hKsq (D x i)) (hp x))) _)


omit [DecidableEq N] in
/-- Transfer the mass of a list of norm at most one across a small perturbation. -/
theorem arrayMass_change (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (U V : Q → I → Matrix N N ℂ) {e : ℝ} (he : 0 ≤ e)
    (hd : √(∑ x, p x * ∑ i, rectSquare (U x i - V x i)) ≤ e)
    (hV : (∑ x, p x * ∑ i, rectSquare (V x i)) ≤ 1) :
    (∑ x, p x * ∑ i, rectSquare (V x i)) - 2 * e ≤
      ∑ x, p x * ∑ i, rectSquare (U x i) := by
  let u := ∑ x, p x * ∑ i, rectSquare (U x i)
  let v := ∑ x, p x * ∑ i, rectSquare (V x i)
  have hu : 0 ≤ u := sum_nonneg fun x _ =>
    mul_nonneg (hp x) (sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (U x i)).trace_nonneg).1)
  have hv : 0 ≤ v := sum_nonneg fun x _ =>
    mul_nonneg (hp x) (sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (V x i)).trace_nonneg).1)
  have h := rectSquare_weighted_triangle p hp U (fun x i => V x i - U x i)
  have hadd (x : Q) (i : I) : U x i + (V x i - U x i) = V x i := by abel
  have hsub (x : Q) (i : I) :
      rectSquare (V x i - U x i) = rectSquare (U x i - V x i) := by
    rw [← neg_sub, rectSquare_neg]
  simp only [hadd, hsub] at h
  have hclose : √v ≤ √u + e := h.trans (add_le_add_right hd _)
  have hvle : √v ≤ 1 := (Real.sqrt_le_sqrt hV).trans_eq Real.sqrt_one
  change v - 2 * e ≤ u
  by_cases hvu : v ≤ u
  · linarith
  · have hule := (Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge hvu))).trans hvle
    have := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hclose) (show 0 ≤ √v + √u
      from add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have := mul_le_mul_of_nonneg_left (show √v + √u ≤ 2 by linarith) he
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]

omit [Fintype N] [Fintype I] [Fintype Q] [DecidableEq N] in
theorem stateCheck_defect_recurrence {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hs : √t ≤ √(d / 2) + 14 * (1 / 100000 : ℝ) ^ 4 + 4 * (1 / 100000 : ℝ) ^ 2) :
    t ≤ 3 / 4 * d + 75 * (1 / 100000 : ℝ) ^ 4 := by
  have hs' : √t ≤ √(d / 2) + 5 * (1 / 100000 : ℝ) ^ 2 := by
    refine hs.trans ?_
    linarith
  have hsq : t ≤ (√(d / 2) + 5 * (1 / 100000 : ℝ) ^ 2) ^ 2 := by
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t, Real.sqrt_nonneg (d / 2)]
  nlinarith [Real.sq_sqrt (show 0 ≤ d / 2 by positivity),
    sq_nonneg (√(d / 2) - 10 * (1 / 100000 : ℝ) ^ 2)]


set_option maxHeartbeats 600000 in
-- The two comparisons combine product-indexed matrix arrays and nested query sums.
theorem stateCheck_M6 (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).PosSemidef)
    (hM1 : ∀ x, ∑ a, M x a = 1)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 100000 : ℝ) ^ 8)
    (hM3 : √(checkedListDefect p M (fun x a => CFC.sqrt (M x a)) W) ≤
      √((∑ i, blockDefect p M (W i)) / 2) + 14 * (1 / 100000 : ℝ) ^ 4) :
    let L (x : Q) := stateCheckFactor (fun a => CFC.sqrt (M x a)) X
    let U (x : Q) (j : A × I) := L x j.1 * W j.2 * (L x j.1)ᴴ
    arrayDefect p M U ≤ 3 / 4 * (∑ i, blockDefect p M (W i)) +
      75 * (1 / 100000 : ℝ) ^ 4 ∧
    (∑ i, rectSquare (W i)) - (∑ i, blockDefect p M (W i)) -
      8 * (1 / 100000 : ℝ) ^ 2 ≤ ∑ x, p x * ∑ j, rectSquare (U x j) := by
  classical
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let U (x : Q) (j : A × I) := L x j.1 * W j.2 * (L x j.1)ᴴ
  let V (x : Q) (j : A × I) := K x j.1 * W j.2 * (K x j.1)ᴴ
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ (hM x a).nonneg
  have hKc (x : Q) (a : A) : (1 - (K x a)ᴴ * K x a).PosSemidef := by
    rw [(hK x a).eq, hsq, ← hM1 x, ← sum_erase_add _ _ (mem_univ a), add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun b _ => hM x b
  have hLc (x : Q) (a : A) : (1 - (L x a)ᴴ * L x a).PosSemidef :=
    stateCheckFactor_contraction (K x) (hK x) hX a
  have hc := weighted_double_sandwich_change p hp K L hKc hLc W hX.isHermitian hl hr
  have hsmall := stateCheck_small_change p hp hp1 M hM hM1 hX ht hδ
  have herror : √(∑ x, p x * ∑ j, rectSquare (U x j - V x j)) ≤
      4 * (1 / 100000 : ℝ) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
    simpa only [Fintype.sum_prod_type, U, V] using
      hc.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))
  have hvd : arrayDefect p M V = checkedListDefect p M K W := by
    simp only [arrayDefect, checkedListDefect, V, Fintype.sum_prod_type, (hK _ _).eq]
    exact sum_congr rfl fun x _ => congrArg (p x * ·) Finset.sum_comm
  have hnonneg (Y : Matrix N N ℂ) := blockDefect_nonneg p hp1 hp M K hK hsq hM1 Y
  have hu : 0 ≤ arrayDefect p M U :=
    sum_nonneg fun x _ => mul_nonneg (hp x) (sum_nonneg fun j _ => hnonneg (U x j))
  have hvm : (∑ x, p x * ∑ j, rectSquare (V x j)) =
      (∑ i, rectSquare (W i)) - ∑ i, blockDefect p M (W i) := by
    calc
      _ = ∑ x, ∑ i, p x * ∑ a, hsSquare (K x a * W i * K x a) := by
        simp only [Fintype.sum_prod_type, V, (hK _ _).eq]
        refine sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        rfl
      _ = ∑ i, ∑ x, p x * ∑ a, hsSquare (K x a * W i * K x a) := Finset.sum_comm
      _ = _ := by
        simp only [blockDefect_check_mass p M K hK hsq, sum_sub_distrib]
        rfl
  have hwm : (∑ i, rectSquare (W i)) ≤ 1 := by
    have hh := (Complex.nonneg_iff.mp hr.trace_nonneg).1
    simp only [Matrix.trace_sub, Matrix.trace_sum, Complex.sub_re, Complex.re_sum, ht] at hh
    exact sub_nonneg.mp hh
  have hv : (∑ x, p x * ∑ j, rectSquare (V x j)) ≤ 1 := by
    rw [hvm]
    exact (sub_le_self _ (sum_nonneg fun i _ => hnonneg (W i))).trans hwm
  change arrayDefect p M U ≤ _ ∧ _ ≤ ∑ x, p x * ∑ j, rectSquare (U x j)
  constructor
  · refine stateCheck_defect_recurrence (sum_nonneg fun i _ => hnonneg (W i)) hu ?_
    have h := arrayDefect_change p hp hp1 M K hK hsq hM1 U V
    rw [hvd] at h
    exact h.trans (add_le_add hM3 herror)
  · have h := arrayMass_change p hp U V (by positivity) herror hv
    rw [hvm] at h
    convert h using 1; ring


/-- Instantiate the state-preserving defect and mass step with the genuine
common-block dilation, so its proof depends on the coupled M3 contraction. -/
theorem stateCheck_commonBlock_M6 {S G : Type*} [Fintype S] [Fintype G] [DecidableEq A]
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8) :
    let L (x : Q) := stateCheckFactor (fun a => CFC.sqrt (M x a)) X
    let U (x : Q) (j : A × I) := L x j.1 * W j.2 * (L x j.1)ᴴ
    arrayDefect law.point M U ≤ 3 / 4 * (∑ i, blockDefect law.point M (W i)) +
      75 * (1 / 100000 : ℝ) ^ 4 ∧
    (∑ i, rectSquare (W i)) - (∑ i, blockDefect law.point M (W i)) -
      8 * (1 / 100000 : ℝ) ^ 2 ≤ ∑ x, law.point x * ∑ j, rectSquare (U x j) := by
  refine stateCheck_M6 law.point law.point_nonneg law.point_total M (fun x => (hM x).1)
    (fun x => (hM x).2) W hX ht hl hr hδ ?_
  have h := block_dilation_contraction law f B hB hcoll M hM havg W hX.isHermitian hl hr
    (η := (1 / 100000 : ℝ) ^ 4) (by positivity) (by rwa [← pow_mul])
  exact h

end Papers.LowTotalDegree.RevisedTensor
