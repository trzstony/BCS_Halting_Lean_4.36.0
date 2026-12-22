module

public import Papers.LowTotalDegree.Dilation
import Mathlib.Tactic

/-!
# Lemma 5.1, first half: the missing probability after one check (`tensor-stability`, revised)

Source: revised `tensor-stability.tex`, Section 5, Lemma `lem:filter`, first assertion and the first
paragraph of its proof.

## Setting

`X` is a Hermitian coefficient matrix and `h(F) = tr X² − ∑_P tr(X F_P X)` (the source normalizes
`tr X² = 1`). Bob has projective measurements `B_z` on symbols at each point `z`. A query `j`
(the pair `(T, z)` of the source) has weight `w_j`, a point `z_j`, and an Alice projective
measurement `A_j`. Labels `P` evaluate to symbols `P(z)`.

* `e_X(F) = ∑_j w_j ∑_P tr((I − A_{j,P(z_j)}) X F_P X)`;
* `F'_P = ∑_j w_j B_{z_j,P(z_j)} F_P B_{z_j,P(z_j)}` — Bob checks one point first;
* `dAB = ∑_j w_j ∑_a ‖A_{j,a} X − X B_{z_j,a}‖²_HS`, the quantity `2δ` of `(eq:AB)`.

## Main result

`filter_first` — if `F` is a submeasurement and `∑ w_j = 1`, then `F'` is a submeasurement and
`√h(F') ≤ √(h(F) + e_X(F)) + √dAB`. With `dAB = 2δ` this is the first half of `(eq:filter)`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Filter

open Matrix Finset Comparison _root_.Papers.LowTotalDegree.Dilation
open scoped MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {L : Type*} [Fintype L] {S : Type*} [Fintype S] [DecidableEq S]
variable {Z : Type*} {J : Type*} [Fintype J]

/-- A projective measurement. -/
def IsProjMeas (B : S → Matrix n n ℂ) : Prop :=
  (∀ a, (B a)ᴴ = B a ∧ B a * B a = B a) ∧ ∑ a, B a = 1

/-- `F` is a submeasurement. -/
def IsSub (F : L → Matrix n n ℂ) : Prop := (∀ P, (F P).PosSemidef) ∧ ∑ P, F P ≤ 1

/-- The missing probability `h(F)` on `|X⟩` (unnormalized). -/
noncomputable def hMiss (X : Matrix n n ℂ) (F : L → Matrix n n ℂ) : ℝ :=
  (X * X).trace.re - ∑ P, (X * F P * X).trace.re

/-- The retained error `e_X(F)`. -/
noncomputable def eX (w : J → ℝ) (z : J → Z) (A : J → S → Matrix n n ℂ) (ev : L → Z → S)
    (X : Matrix n n ℂ) (F : L → Matrix n n ℂ) : ℝ :=
  ∑ j, w j * ∑ P, ((1 - A j (ev P (z j))) * X * F P * X).trace.re

/-- The filtered submeasurement `F'`. -/
noncomputable def filt (w : J → ℝ) (z : J → Z) (B : Z → S → Matrix n n ℂ) (ev : L → Z → S)
    (F : L → Matrix n n ℂ) (P : L) : Matrix n n ℂ :=
  ∑ j, (w j : ℂ) • (B (z j) (ev P (z j)) * F P * B (z j) (ev P (z j)))

/-- `dAB = ∑_j w_j ∑_a ‖A_{j,a} X − X B_{z_j,a}‖²`. -/
noncomputable def dAB (w : J → ℝ) (z : J → Z) (A : J → S → Matrix n n ℂ)
    (B : Z → S → Matrix n n ℂ) (X : Matrix n n ℂ) : ℝ :=
  ∑ j, w j * ∑ a, ‖hs (A j a * X - X * B (z j) a)‖ ^ 2

/-- Grouping by the symbol at `z`. -/
def grp (ev : L → Z → S) (F : L → Matrix n n ℂ) (z : Z) (a : S) : Matrix n n ℂ :=
  ∑ P ∈ univ.filter (fun P => ev P z = a), F P

omit [Fintype n] [DecidableEq n] in
lemma grp_sum (ev : L → Z → S) (F : L → Matrix n n ℂ) (z : Z) : ∑ a, grp ev F z a = ∑ P, F P := by
  simp only [grp]; exact Finset.sum_fiberwise _ _ _

omit [Fintype S] [Fintype n] in
lemma grp_le {ev : L → Z → S} {F : L → Matrix n n ℂ} (hF : IsSub F) (z : Z) (a : S) :
    grp ev F z a ≤ 1 := by
  refine le_trans ?_ hF.2
  rw [grp, ← Finset.sum_filter_add_sum_filter_not univ (fun P => ev P z = a)]
  exact le_add_of_nonneg_right (posSemidef_sum _ fun P _ => hF.1 P).nonneg

/-- `∑_P M_{P(z)} F_P = ∑_a M_a F[z]_a`. -/
lemma sum_eval {T : Type*} [AddCommMonoid T] (ev : L → Z → S) (z : Z) (g : S → L → T) :
    ∑ P, g (ev P z) P = ∑ a, ∑ P ∈ univ.filter (fun P => ev P z = a), g a P := by
  rw [← Finset.sum_fiberwise univ (fun P => ev P z)]
  exact sum_congr rfl fun a _ => sum_congr rfl fun P hP => by rw [(mem_filter.mp hP).2]

lemma hs_mul_sqrt_le {Y R : Matrix n n ℂ} (hR : R.PosSemidef) (hR1 : R ≤ 1) :
    ‖hs (Y * CFC.sqrt R)‖ ^ 2 ≤ ‖hs Y‖ ^ 2 := by
  rw [hs_norm_sq, hs_norm_sq, conjTranspose_mul, Merge.sqrt_herm,
    show CFC.sqrt R * Yᴴ * (Y * CFC.sqrt R) = CFC.sqrt R * (Yᴴ * Y * CFC.sqrt R) by
      simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc, Merge.sqrt_sq hR]
  have := re_trace_mul_nonneg (posSemidef_conjTranspose_mul_self Y)
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hR1))
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at this
  linarith

set_option linter.unusedDecidableInType false in
lemma hs_sqrt_sq {Y R : Matrix n n ℂ} (hR : R.PosSemidef) :
    ‖hs (Y * CFC.sqrt R)‖ ^ 2 = (Y * R * Yᴴ).trace.re := by
  rw [hs_norm_sq, conjTranspose_mul, Merge.sqrt_herm,
    show CFC.sqrt R * Yᴴ * (Y * CFC.sqrt R) = CFC.sqrt R * (Yᴴ * Y * CFC.sqrt R) by
      simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc, Merge.sqrt_sq hR,
    trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- Weighted direct-sum norms. -/
lemma norm_vecList_weighted {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ x, 0 ≤ c x)
    (Y : ι → Matrix n n ℂ) :
    ‖vecList fun x => ((√(c x) : ℝ) : ℂ) • Y x‖ ^ 2 = ∑ x, c x * ‖hs (Y x)‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_vecList, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul, trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc x), RCLike.re_to_complex,
    Complex.re_ofReal_mul, hs_norm_sq]

omit [DecidableEq S] in
/-- **Lemma 5.1, first half.** `F'` is a submeasurement and
`√h(F') ≤ √(h(F) + e_X(F)) + √dAB`. -/
theorem filter_first (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (z : J → Z)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j)) {B : Z → S → Matrix n n ℂ}
    (hB : ∀ z, IsProjMeas (B z)) (ev : L → Z → S) {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {F : L → Matrix n n ℂ} (hF : IsSub F) :
    IsSub (filt w z B ev F) ∧
      √(hMiss X (filt w z B ev F)) ≤ √(hMiss X F + eX w z A ev X F) + √(dAB w z A B X) := by
  classical
  set Fg : J → S → Matrix n n ℂ := fun j a => grp ev F (z j) a
  set R : J → S → Matrix n n ℂ := fun j a => 1 - Fg j a
  have hFg : ∀ j a, (Fg j a).PosSemidef := fun j a => posSemidef_sum _ fun P _ => hF.1 P
  have hR : ∀ j a, (R j a).PosSemidef := fun j a =>
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (grp_le hF (z j) a))
  have hR1 : ∀ j a, R j a ≤ 1 := fun j a => sub_le_self _ (hFg j a).nonneg
  have hBh : ∀ z a, (B z a)ᴴ = B z a := fun z a => ((hB z).1 a).1
  have hAh : ∀ j a, (A j a)ᴴ = A j a := fun j a => ((hA j).1 a).1
  -- the inner sums, grouped by symbol
  have hBsum : ∀ j, ∑ P, B (z j) (ev P (z j)) * F P * B (z j) (ev P (z j)) =
      ∑ a, B (z j) a * Fg j a * B (z j) a := fun j => by
    rw [sum_eval ev (z j) (fun a P => B (z j) a * F P * B (z j) a)]
    exact sum_congr rfl fun a _ => by simp only [Fg, grp, ← Finset.sum_mul, ← Finset.mul_sum]
  have hBB : ∀ j, ∑ a, B (z j) a * B (z j) a = 1 := fun j => by
    simp only [fun a => ((hB (z j)).1 a).2, (hB (z j)).2]
  refine ⟨⟨fun P => ?_, ?_⟩, ?_⟩
  · refine posSemidef_sum _ fun j _ => ?_
    have := (hF.1 P).mul_mul_conjTranspose_same (B (z j) (ev P (z j)))
    rw [hBh] at this
    exact this.smul (by exact_mod_cast hw j)
  · rw [← sub_nonneg]
    have : 1 - ∑ P, filt w z B ev F P =
        ∑ j, (w j : ℂ) • ∑ a, B (z j) a * R j a * B (z j) a := by
      simp only [filt]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, hBsum, R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Finset.sum_sub_distrib, hBB, smul_sub]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
    rw [this]
    refine (posSemidef_sum _ fun j _ => ?_).nonneg
    refine PosSemidef.smul (posSemidef_sum _ fun a _ => ?_) (by exact_mod_cast hw j)
    have := (hR j a).mul_mul_conjTranspose_same (B (z j) a)
    rwa [hBh] at this
  · -- the two vectors
    set U := vecList fun x : J × S => ((√(w x.1) : ℝ) : ℂ) •
      (X * B (z x.1) x.2 * CFC.sqrt (R x.1 x.2))
    set W := vecList fun x : J × S => ((√(w x.1) : ℝ) : ℂ) •
      (A x.1 x.2 * X * CFC.sqrt (R x.1 x.2))
    have htr : ∀ (M : Matrix n n ℂ), (M * X * X).trace = (X * M * X).trace := fun M => by
      rw [trace_mul_comm, ← Matrix.mul_assoc]
    -- `‖U‖² = h(F')`
    have hU : ‖U‖ ^ 2 = hMiss X (filt w z B ev F) := by
      rw [norm_vecList_weighted (fun x : J × S => w x.1) (fun x => hw x.1), Fintype.sum_prod_type]
      simp only [hs_sqrt_sq (hR _ _), conjTranspose_mul, hX.eq, hBh]
      have : ∀ j, ∑ a, w j * (X * B (z j) a * R j a * (B (z j) a * X)).trace.re =
          w j * ((X * X).trace.re - ∑ a, (X * (B (z j) a * Fg j a * B (z j) a) * X).trace.re) :=
        fun j => by
        rw [← Finset.mul_sum]
        congr 1
        have hXX : X * X = ∑ a, X * (B (z j) a * B (z j) a) * X := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hBB, Matrix.mul_one]
        rw [hXX, trace_sum, Complex.re_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [← Complex.sub_re, ← trace_sub]
        congr 2
        simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [sum_congr rfl fun j _ => this j]
      simp only [hMiss, filt, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        trace_sum, trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [sum_eval ev (z j) (fun a P => (X * (B (z j) a * F P * B (z j) a) * X).trace.re)]
      refine sum_congr rfl fun a _ => ?_
      simp only [Fg, grp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
    -- `‖W‖² = h(F) + e_X(F)`
    have hW : ‖W‖ ^ 2 = hMiss X F + eX w z A ev X F := by
      rw [norm_vecList_weighted (fun x : J × S => w x.1) (fun x => hw x.1), Fintype.sum_prod_type]
      simp only [hs_sqrt_sq (hR _ _), conjTranspose_mul, hX.eq, hAh]
      have : ∀ j, ∑ a, w j * (A j a * X * R j a * (X * A j a)).trace.re =
          w j * ((X * X).trace.re - ∑ P, (A j (ev P (z j)) * X * F P * X).trace.re) :=
        fun j => by
        rw [← Finset.mul_sum]
        congr 1
        have h1 : ∀ a, (A j a * X * R j a * (X * A j a)).trace =
            (A j a * X * X).trace - (A j a * X * Fg j a * X).trace := fun a => by
          rw [← trace_sub, show A j a * X * R j a * (X * A j a) =
            A j a * (X * R j a * X * A j a) by simp only [Matrix.mul_assoc], trace_mul_comm,
            show X * R j a * X * A j a * A j a = X * R j a * X * (A j a * A j a) by
              simp only [Matrix.mul_assoc], ((hA j).1 a).2, trace_mul_comm]
          congr 1
          simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        simp only [h1, Complex.sub_re, Finset.sum_sub_distrib]
        congr 1
        · rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, (hA j).2,
            Matrix.one_mul]
        · rw [sum_eval ev (z j) (fun a P => (A j a * X * F P * X).trace.re)]
          refine sum_congr rfl fun a _ => ?_
          simp only [Fg, grp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
      rw [sum_congr rfl fun j _ => this j]
      simp only [hMiss, eX, Matrix.sub_mul, trace_sub, Complex.sub_re,
        Finset.sum_sub_distrib, mul_sub, ← Finset.sum_mul, hw1, one_mul]
      ring
    -- `‖U − W‖² ≤ dAB`
    have hUW : ‖U - W‖ ^ 2 ≤ dAB w z A B X := by
      have hsub : U - W = vecList fun x : J × S => ((√(w x.1) : ℝ) : ℂ) •
          ((X * B (z x.1) x.2 - A x.1 x.2 * X) * CFC.sqrt (R x.1 x.2)) := by
        simp only [U, W, Matrix.sub_mul, smul_sub]; rfl
      rw [hsub, norm_vecList_weighted (fun x : J × S => w x.1) (fun x => hw x.1),
        Fintype.sum_prod_type, dAB]
      refine sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hw j)
      refine (hs_mul_sqrt_le (hR j a) (hR1 j a)).trans (le_of_eq ?_)
      rw [show X * B (z j) a - A j a * X = -(A j a * X - X * B (z j) a) by abel]
      rw [show hs (-(A j a * X - X * B (z j) a)) = -hs (A j a * X - X * B (z j) a) from rfl,
        norm_neg]
    rw [← hU, ← hW, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    calc ‖U‖ = ‖W + (U - W)‖ := by rw [add_sub_cancel]
      _ ≤ ‖W‖ + ‖U - W‖ := norm_add_le _ _
      _ ≤ ‖W‖ + √(dAB w z A B X) := by
          gcongr
          rw [← Real.sqrt_sq (norm_nonneg (U - W))]
          exact Real.sqrt_le_sqrt hUW

end Papers.LowTotalDegree.Filter
