module

public import Papers.LowTotalDegree.BCSHalting.OptimalAbstention
public import Papers.LowTotalDegree.BCSHalting.FreshJointTrace
public import Papers.LowTotalDegree.RevisedTensor.EnvelopeCost
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N Q A : Type*} [Fintype N] [Fintype Q] [Fintype A]

omit [Fintype Q] [Fintype A] in
theorem fresh_trace_skew {X Y K : Matrix N N ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hK : K.IsHermitian) :
    (Y * K * (K * X - X * K)).trace.re =
      ((K * Y - Y * K)ᴴ * (K * X - X * K)).trace.re / 2 := by
  let C := K * X - X * K
  have hC : Cᴴ = -C := by
    simp only [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX.eq, hK.eq]
    abel
  have hr : (Y * K * C).trace.re = - (K * Y * C).trace.re := by
    have h := congrArg Complex.re (Matrix.trace_conjTranspose (Y * K * C))
    simp only [Matrix.conjTranspose_mul, hC, hK.eq, hY.eq, Matrix.neg_mul, Matrix.trace_neg,
      Complex.neg_re, Complex.star_def, Complex.conj_re] at h
    rw [Matrix.trace_mul_comm C (K * Y)] at h
    exact h.symm
  change (Y * K * C).trace.re = ((K * Y - Y * K)ᴴ * C).trace.re / 2
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hK.eq, hY.eq,
    Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  linarith

omit [Fintype Q] in
theorem sum_right_rectSquare [DecidableEq N] (K : A → Matrix N N ℂ)
    (hK : ∀ a, (K a).IsHermitian) (hc : (∑ a, K a * K a) = 1)
    (D : Matrix N N ℂ) :
    ∑ a, rectSquare (D * K a) = rectSquare D := by
  have hh (a : A) : rectSquare (D * K a) = ((Dᴴ * D) * (K a * K a)).trace.re := by
    rw [rectSquare, Matrix.conjTranspose_mul, (hK a).eq, Matrix.mul_assoc (K a) Dᴴ,
      Matrix.trace_mul_comm (K a)]
    simp only [Matrix.mul_assoc]
  simp only [hh, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hc, Matrix.mul_one]
  rfl

set_option maxHeartbeats 500000 in
-- The two weighted Cauchy–Schwarz estimates are rewritten under two finite sums.
theorem fresh_weight_cross_bound [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ z, 0 ≤ p z) (hp₁ : ∑ z, p z = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ z, Comparison.IsPOVM (M z))
    {X Y : Matrix N N ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (F : Matrix N N ℂ) :
    let K := fun z a => CFC.sqrt (M z a)
    (∑ z, p z * ∑ a, (F * X * K z a * (K z a * X - X * K z a)).trace.re) ≤
      √(2 * blockDefect p M X) *
        (√(hsSquare (F * X - Y)) + √(2 * blockDefect p M Y) / 2) := by
  dsimp only
  let K (z : Q) (a : A) := CFC.sqrt (M z a)
  let D := F * X - Y
  let CX (z : Q) (a : A) := K z a * X - X * K z a
  let CY (z : Q) (a : A) := K z a * Y - Y * K z a
  have hK (z a) : (K z a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hK₂ (z a) : K z a * K z a = M z a :=
    CFC.sqrt_mul_sqrt_self _ ((hM z).1 a).nonneg
  have hcom (z) : ∑ a, K z a * K z a = 1 := by simp only [hK₂, (hM z).2]
  have hbX := block_sqrt_commutator_budget p hp₁ hp M (fun z => (hM z).1)
    (fun z => (hM z).2) hX
  have hbY := block_sqrt_commutator_budget p hp₁ hp M (fun z => (hM z).1)
    (fun z => (hM z).2) hY
  have d₁ := weighted_trace_cauchy p hp (fun z a => (D * K z a)ᴴ) CX
  have d₂ := weighted_trace_cauchy p hp CY CX
  simp only [Matrix.conjTranspose_conjTranspose, rectSquare_adjoint,
    sum_right_rectSquare _ (hK _) (hcom _), ← Finset.sum_mul, hp₁, one_mul] at d₁
  have hm (z a) : (F * X * K z a * CX z a).trace.re =
      (D * K z a * CX z a).trace.re + ((CY z a)ᴴ * CX z a).trace.re / 2 := by
    have hh : F * X = D + Y := (sub_add_cancel (F * X) Y).symm
    nth_rw 1 [hh]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
      fresh_trace_skew hX hY (hK z a)]
  change (∑ z, p z * ∑ a, (F * X * K z a * CX z a).trace.re) ≤ _
  simp only [hm, sum_add_distrib, mul_add, ← sum_div, ← mul_div_assoc]
  have hx : (∑ z, p z * ∑ a, rectSquare (CX z a)) ≤ 2 * blockDefect p M X := hbX
  have hy : (∑ z, p z * ∑ a, rectSquare (CY z a)) ≤ 2 * blockDefect p M Y := hbY
  have h₁ := d₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _))
  have h₂ := d₂.trans (mul_le_mul (Real.sqrt_le_sqrt hy) (Real.sqrt_le_sqrt hx)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h₃ := add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by norm_num : (0 : ℝ) ≤ 2))
  exact h₃.trans_eq (by
    rw [show rectSquare D = hsSquare (F * X - Y) from rfl]
    ring)

set_option maxHeartbeats 500000 in
-- Pulling the square root F around the trace requires noncommutative matrix identities.
theorem fresh_weight_delta [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ z, 0 ≤ p z) (hp₁ : ∑ z, p z = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ z, Comparison.IsPOVM (M z))
    {X Y F : Matrix N N ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hF : F.PosSemidef) (hYF : Y * Y = X * F * X)
    {s : ℝ} (hs : 0 ≤ s)
    (hD : √(hsSquare (F * X - Y)) ≤ 40 * √s)
    (hdy : blockDefect p M Y ≤ 2 * s) :
    let K := fun z a => CFC.sqrt (M z a)
    let L := CFC.sqrt F
    (Y * Y).trace.re - (∑ z, p z * ∑ a, rectSquare (X * K z a * L)) ≤
      116 * √(s * blockDefect p M X) := by
  dsimp only
  let K (z : Q) (a : A) := CFC.sqrt (M z a)
  let L := CFC.sqrt F
  have hL : L.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hL₂ : L * L = F := CFC.sqrt_mul_sqrt_self _ hF.nonneg
  have hK (z a) : (K z a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hK₂ (z a) : K z a * K z a = M z a :=
    CFC.sqrt_mul_sqrt_self _ ((hM z).1 a).nonneg
  have hcom (z) : ∑ a, K z a * K z a = 1 := by simp only [hK₂, (hM z).2]
  have hm (z a) : rectSquare (K z a * X * L) = rectSquare (L * X * K z a) := by
    rw [← rectSquare_adjoint (K z a * X * L)]
    simp only [Matrix.conjTranspose_mul, hL.eq, hX.eq, (hK z a).eq, Matrix.mul_assoc]
  have ha : (∑ z, p z * ∑ a, rectSquare (K z a * X * L)) = (Y * Y).trace.re := by
    simp only [hm, sum_right_rectSquare _ (hK _) (hcom _), ← Finset.sum_mul, hp₁, one_mul]
    rw [hYF, rectSquare, Matrix.conjTranspose_mul, hX.eq, hL.eq, Matrix.mul_assoc X L,
      ← Matrix.mul_assoc L L, hL₂, Matrix.mul_assoc]
  have hh (z a) :
      rectSquare (K z a * X * L) - rectSquare (X * K z a * L) ≤
        2 * (F * X * K z a * (K z a * X - X * K z a)).trace.re := by
    let A := K z a * X * L
    let B := X * K z a * L
    have h := fresh_rectSquare_sub A B
    have hmul : (Aᴴ * (A - B)).trace.re =
        (F * X * K z a * (K z a * X - X * K z a)).trace.re := by
      simp only [A, B, ← Matrix.sub_mul, Matrix.conjTranspose_mul, hL.eq, hX.eq, (hK z a).eq]
      let C := X * (K z a * (K z a * X - X * K z a))
      have he : L * (X * K z a) * ((K z a * X - X * K z a) * L) = (L * C) * L := by
        simp only [C, Matrix.mul_assoc]
      rw [he, Matrix.trace_mul_comm (L * C) L, ← Matrix.mul_assoc, hL₂]
      simp only [C, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ← rectSquare] at hmul
    change rectSquare A - rectSquare B ≤ _
    have hn : 0 ≤ rectSquare (A - B) := hsSquare_nonneg (A - B)
    linarith only [h, hmul, hn]
  have htotal := sum_le_sum fun z (_ : z ∈ univ) =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun a (_ : a ∈ univ) => hh z a) (hp z)
  simp only [sum_sub_distrib, mul_sub (α := ℝ)] at htotal
  rw [ha] at htotal
  have hfactor : (∑ z, p z * ∑ a, 2 * (F * X * K z a * (K z a * X - X * K z a)).trace.re) =
      2 * ∑ z, p z * ∑ a, (F * X * K z a * (K z a * X - X * K z a)).trace.re := by
    simp only [← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z _ => by ring
  rw [hfactor] at htotal
  have cross := fresh_weight_cross_bound p hp hp₁ M hM hX hY F
  dsimp only at cross
  have hY' : √(2 * blockDefect p M Y) / 2 ≤ √s := by
    have h := Real.sqrt_le_sqrt (show 2 * blockDefect p M Y ≤ 4 * s by linarith)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by norm_num] at h
    linarith
  have hcoef : 2 * √(2 : ℝ) * 41 ≤ 116 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  change (Y * Y).trace.re - (∑ z, p z * ∑ a, rectSquare (X * K z a * L)) ≤ _
  refine htotal.trans ((mul_le_mul_of_nonneg_left cross (by norm_num)).trans ?_)
  have hbound := mul_le_mul_of_nonneg_left (add_le_add hD hY')
    (Real.sqrt_nonneg (2 * blockDefect p M X))
  refine (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans ?_
  rw [Real.sqrt_mul hs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hl := mul_le_mul_of_nonneg_right hcoef
    (mul_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg (blockDefect p M X)))
  convert hl using 1; ring

variable {I J : Type*} [Fintype I] [Fintype J]

set_option maxHeartbeats 500000 in
-- This identity reorganizes the label partition, outcome partition, and Gram sum.
open scoped Classical in
theorem fresh_weight_change
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    {X : Matrix N N ℂ} (U : I → Matrix N J ℂ)
    (W W' : Option (Q → A) → Matrix N N ℂ)
    (hW' : Ensemble (X * X) W')
    (table : I → Q → A)
    (hret : ∀ f, W' (some f) = ∑ z, (p z : ℂ) •
      ∑ i ∈ univ.filter (fun i => table i = f),
        (X * CFC.sqrt (M z (table i z)) * U i) * (X * CFC.sqrt (M z (table i z)) * U i)ᴴ) :
    let K := fun z a => CFC.sqrt (M z a)
    let F := ∑ i, U i * (U i)ᴴ
    let L := CFC.sqrt F
    let lost := ∑ z, p z * ∑ i, ∑ a,
      if a ≠ table i z then rectSquare (X * K z a * U i) else 0
    (W' none).trace.re - (W none).trace.re =
      lost + ((X * X - W none).trace.re - (∑ z, p z * ∑ a, rectSquare (X * K z a * L))) := by
  classical
  dsimp only
  let K (z : Q) (a : A) := CFC.sqrt (M z a)
  let F := ∑ i, U i * (U i)ᴴ
  let L := CFC.sqrt F
  have hF : F.PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    Matrix.posSemidef_self_mul_conjTranspose (U i)
  have hL : L.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hL₂ : L * L = F := CFC.sqrt_mul_sqrt_self _ hF.nonneg
  let C (z : Q) (i : I) (a : A) := X * K z a * U i
  let V (z : Q) (i : I) := C z i (table i z)
  have hret' (f : Q → A) :
      W' (some f) = ∑ z, (p z : ℂ) •
        ∑ i ∈ univ.filter (fun i => table i = f), V z i * (V z i)ᴴ := hret f
  have hretSum : (∑ f, W' (some f)) = ∑ z, (p z : ℂ) • ∑ i, V z i * (V z i)ᴴ := by
    simp only [hret']
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← smul_sum, sum_fiberwise_eq_sum_filter (s := univ) (t := univ) (g := table)]
    simp
  have hnew := hW'.2
  rw [Fintype.sum_option, hretSum] at hnew
  have hnewTrace := congrArg (fun D : Matrix N N ℂ => D.trace.re) hnew
  simp only [Matrix.trace_add, Complex.add_re, Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, ← rectSquare_trace_output] at hnewTrace
  have hpart (z i) :
      (∑ a, if a ≠ table i z then rectSquare (C z i a) else 0) + rectSquare (V z i) =
        ∑ a, rectSquare (C z i a) := by
    have h := sum_filter_add_sum_filter_not univ (fun a => a ≠ table i z)
      (fun a => rectSquare (C z i a))
    simpa only [sum_filter, not_not, Finset.sum_ite_eq', mem_univ, ite_true, V] using h
  have hfull (z a) :
      (∑ i, rectSquare (C z i a)) = rectSquare (X * K z a * L) := by
    have h := right_gram_collapse (X * K z a) (fun i => (U i)ᴴ)
    simp only [Matrix.conjTranspose_conjTranspose] at h
    change (∑ i, rectSquare (C z i a)) =
      (X * K z a * F * (X * K z a)ᴴ).trace.re at h
    rw [h, ← hL₂, rectSquare_trace_output (X * K z a * L)]
    simp only [Matrix.conjTranspose_mul, hL.eq, Matrix.mul_assoc]
  have hsplit :
      (∑ z, p z * ∑ i, ∑ a, if a ≠ table i z then rectSquare (C z i a) else 0) +
      (∑ z, p z * ∑ i, rectSquare (V z i)) =
        ∑ z, p z * ∑ a, rectSquare (X * K z a * L) := by
    simp only [← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun z _ => congrArg (p z * ·) ?_
    rw [show (∑ i, ((∑ a, if a ≠ table i z then rectSquare (C z i a) else 0) +
      rectSquare (V z i))) = ∑ i, ∑ a, rectSquare (C z i a) from
        sum_congr rfl fun i _ => hpart z i, sum_comm]
    exact sum_congr rfl fun a _ => hfull z a
  change (W' none).trace.re - (W none).trace.re =
    (∑ z, p z * ∑ i, ∑ a, if a ≠ table i z then rectSquare (C z i a) else 0) +
      ((X * X - W none).trace.re - (∑ z, p z * ∑ a, rectSquare (X * K z a * L)))
  rw [Matrix.trace_sub, Complex.sub_re]
  linarith only [hnewTrace, hsplit]

set_option maxHeartbeats 500000 in
-- Instantiating the optimizer's support projection involves matrix CFC expressions.
open scoped Classical in
theorem optimal_fresh_weight_change [DecidableEq N] [Nonempty A]
    (p : Q → ℝ) (hp : ∀ z, 0 ≤ p z) (hp₁ : ∑ z, p z = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ z, Comparison.IsPOVM (M z))
    {X : Matrix N N ℂ} (hX : X.PosSemidef) (U : I → Matrix N J ℂ)
    (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    (W W' : Option (Q → A) → Matrix N N ℂ)
    (hW : Ensemble (X * X) W) (hW' : Ensemble (X * X) W')
    (hmin : ∀ V, Ensemble (X * X) V → ensembleCost (abstainingCosts p M) W ≤
      ensembleCost (abstainingCosts p M) V)
    (hGram : (∑ i, (X * U i) * (X * U i)ᴴ) = X * X - W none)
    (table : I → Q → A)
    (hret : ∀ f, W' (some f) = ∑ z, (p z : ℂ) •
      ∑ i ∈ univ.filter (fun i => table i = f),
        (X * CFC.sqrt (M z (table i z)) * U i) * (X * CFC.sqrt (M z (table i z)) * U i)ᴴ) :
    let s := ∑ f, (abstainingCosts p M (some f) * W (some f)).trace.re
    let e := blockDefect p M X
    let lost := ∑ z, p z * ∑ i, ∑ a,
      if a ≠ table i z then rectSquare (X * CFC.sqrt (M z a) * U i) else 0
    (W' none).trace.re - (W none).trace.re ≤ lost + 116 * √(s * e) := by
  dsimp only
  let s := ∑ f, (abstainingCosts p M (some f) * W (some f)).trace.re
  let Y := CFC.sqrt (∑ f : Q → A, W (some f))
  let Z := CFC.sqrt (W none)
  let F := ∑ i, U i * (U i)ᴴ
  let B := 1 - F
  have hY : Y.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hZ : Z.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hF : F.PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    Matrix.posSemidef_self_mul_conjTranspose (U i)
  have hB : B.PosSemidef := hU
  have hB₂ : (B - B * B).PosSemidef := by
    have hc : Commute B F := (Commute.one_left _).sub_left (Commute.refl _)
    have hh := (Commute.mul_nonneg hB.nonneg hF.nonneg hc).posSemidef
    have he : F = 1 - B := by simp [B]
    rw [he, Matrix.mul_sub, mul_one] at hh
    exact hh
  have hY₂ : Y * Y = ∑ f : Q → A, W (some f) := CFC.sqrt_mul_sqrt_self _
    (Matrix.posSemidef_sum _ fun f _ => hW.1 (some f)).nonneg
  have hZ₂ : Z * Z = W none := CFC.sqrt_mul_sqrt_self _ (hW.1 none).nonneg
  have hstate : X * X = Y * Y + Z * Z := by
    rw [hY₂, hZ₂, add_comm, ← Fintype.sum_option]
    exact hW.2.symm
  have hforward : X * F * X = X * X - W none := by
    have h (i : I) : (X * U i) * (X * U i)ᴴ = (X * (U i * (U i)ᴴ)) * X := by
      simp only [Matrix.conjTranspose_mul, hX.isHermitian.eq, Matrix.mul_assoc]
    simp only [h, ← Matrix.sum_mul, ← Matrix.mul_sum] at hGram
    exact hGram
  have hBZ : X * B * X = Z * Z := by
    simp only [B, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hforward,
      sub_sub_cancel, hZ₂]
  have hYF : Y * Y = X * F * X := by rw [hforward, hstate, hZ₂, add_sub_cancel_right]
  obtain ⟨P, hPH, hP₂, hPZ, hZP, hn⟩ := optimal_abstention_overlap (X * X) p hp hp₁ M hM W hW hmin
  have hfil := abstention_filter_close hX hY hZ hPH hP₂ hPZ hZP hstate hB.isHermitian hB₂ hBZ
  have hD : √(hsSquare (F * X - Y)) ≤ 40 * √s := by
    have ha := Real.sqrt_le_sqrt hn
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64), show √(64 : ℝ) = 8 by norm_num] at ha
    simp only [B, sub_sub_cancel] at hfil
    linarith only [ha, hfil]
  have hs : 0 ≤ s := sum_nonneg fun f _ =>
    Comparison.re_trace_mul_nonneg (abstaining_table_is_effect p hp hp₁ M hM f).1 (hW.1 _)
  have hdy : blockDefect p M Y ≤ 2 * s :=
    ensemble_cost_controls_defect p hp hp₁ M hM (fun f => W (some f)) (fun f => hW.1 _)
  have hδ := fresh_weight_delta p hp hp₁ M hM hX.isHermitian hY.isHermitian hF hYF hs hD hdy
  dsimp only at hδ
  rw [hYF, hforward] at hδ
  rw [fresh_weight_change p M U W W' hW' table hret]
  dsimp only
  exact add_le_add_right hδ _

end Papers.LowTotalDegree.BCSHalting
