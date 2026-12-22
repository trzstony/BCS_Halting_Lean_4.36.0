module

public import Papers.LowTotalDegree.Filter
public import Papers.LowTotalDegree.Sampling
public import Papers.LowTotalDegree.TensorBookkeeping
import Mathlib.Tactic

/-!
# The retained error and iteration of the point check

Source: revised `tensor-stability.tex`, Section 5, Lemma 5.1 and equation `eq:iter`.
The finite coupling comprises the old query `(S,x)`, the common block query `(T,x)`,
and the check query `(T,z)`. Its hypotheses are sampling identities and a collision
condition for pairs of deterministic words. The estimates on operators are proved below.
-/

@[expose] public section

namespace Papers.LowTotalDegree.FilterIteration

open Matrix Finset Comparison
open _root_.Papers.LowTotalDegree.Dilation _root_.Papers.LowTotalDegree.Filter
open scoped MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {L : Type*} [Fintype L] {S : Type*} [Fintype S] [DecidableEq S]
variable {Z J K T G : Type*} [Fintype J] [Fintype K] [Finite T] [DecidableEq T] [Fintype G]

/-- The coupling used for the two swaps in the filter. The three query marginals are the
original block-point law. The check point is independent of the original query. -/
structure Coupling (w : J → ℝ) (z : J → Z) (K : Type*) [Fintype K] where
  mass : K → ℝ
  nonneg : ∀ k, 0 ≤ mass k
  old : K → J
  common : K → J
  check : K → J
  samePoint : ∀ k, z (old k) = z (common k)
  oldLaw : ∀ f : J → ℝ, ∑ k, mass k * f (old k) = ∑ j, w j * f j
  commonLaw : ∀ f : J → ℝ, ∑ k, mass k * f (common k) = ∑ j, w j * f j
  checkLaw : ∀ f : J → ℝ, ∑ k, mass k * f (check k) = ∑ j, w j * f j
  independent : ∀ f : J → Z → ℝ, ∑ k, mass k * f (old k) (z (check k)) =
    ∑ j, w j * ∑ i, w i * f j (z i)

omit [DecidableEq n] in
private lemma proj_pos {P : Matrix n n ℂ} (hp : Pᴴ = P) (hp2 : P * P = P) :
    P.PosSemidef := by
  simpa only [hp, hp2] using posSemidef_conjTranspose_mul_self P

omit [Fintype n] in
private lemma compl_herm {P : Matrix n n ℂ} (hp : Pᴴ = P) : (1 - P)ᴴ = 1 - P := by
  rw [conjTranspose_sub, conjTranspose_one, hp]

private lemma compl_sq {P : Matrix n n ℂ} (hp2 : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hp2, sub_self,
    sub_zero]

omit [DecidableEq n] in
private lemma hs_mul_sq (Y K : Matrix n n ℂ) :
    ‖hs (Y * K)‖ ^ 2 = (Y * (K * Kᴴ) * Yᴴ).trace.re := by
  rw [hs_norm_sq, trace_mul_comm, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

set_option linter.unusedDecidableInType false in
private lemma hs_proj_trace {P Y M : Matrix n n ℂ} (hp : Pᴴ = P) (hp2 : P * P = P)
    (hM : M.PosSemidef) :
    ‖hs (P * Y * CFC.sqrt M)‖ ^ 2 = (P * Y * M * Yᴴ).trace.re := by
  rw [hs_sqrt_sq hM, conjTranspose_mul, hp]
  congr 1
  calc (P * Y * M * (Yᴴ * P)).trace = ((Y * M * Yᴴ) * (P * P)).trace := by
         rw [show P * Y * M * (Yᴴ * P) = P * ((Y * M * Yᴴ) * P) by
           simp only [Matrix.mul_assoc], trace_mul_comm]
         simp only [Matrix.mul_assoc]
    _ = (P * Y * M * Yᴴ).trace := by
         rw [hp2, trace_mul_comm]
         simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
private lemma hs_left_proj_le {P Y : Matrix n n ℂ} (hp : Pᴴ = P) (hp2 : P * P = P) :
    ‖hs (P * Y)‖ ^ 2 ≤ ‖hs Y‖ ^ 2 := by
  classical
  have hpos := re_trace_mul_nonneg (proj_pos (compl_herm hp) (compl_sq hp2))
    (posSemidef_self_mul_conjTranspose Y)
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hpos
  rw [hs_norm_sq, hs_norm_sq, conjTranspose_mul, hp,
    show Yᴴ * P * (P * Y) = Yᴴ * ((P * P) * Y) by simp only [Matrix.mul_assoc],
    hp2, trace_mul_comm Yᴴ (P * Y), trace_mul_comm Yᴴ Y]
  simpa only [Matrix.mul_assoc] using sub_nonneg.mp hpos

set_option linter.unusedDecidableInType false in
private lemma hs_sqrt_gram {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M * (CFC.sqrt M)ᴴ = M := by
  rw [Merge.sqrt_herm, Merge.sqrt_sq hM]

omit [DecidableEq S] in
private lemma point_sub {B : Z → S → Matrix n n ℂ} (hB : ∀ x, IsProjMeas (B x))
    (ev : L → Z → S) {F : L → Matrix n n ℂ} (hF : IsSub F) (x : Z) :
    IsSub (fun P => B x (ev P x) * F P * B x (ev P x)) := by
  let pts : Unit → Z := fun _ => x
  have h := filter_first (J := Unit) (fun _ => 1) (fun _ => zero_le_one) (by simp) pts
    (fun _ => hB x) hB ev (Matrix.isHermitian_zero : (0 : Matrix n n ℂ).IsHermitian) hF
  have hf : filt (J := Unit) (fun _ => 1) pts B ev F =
      fun P => B x (ev P x) * F P * B x (ev P x) := by
    funext P
    simp only [filt, Fintype.sum_unique, Complex.ofReal_one, one_smul, pts]
  exact hf ▸ h.1

omit [DecidableEq S] in
private lemma sum_hs_group_le (ev : L → Z → S) (z : Z)
    (Y : S → Matrix n n ℂ) (R : L → Matrix n n ℂ)
    (hR : IsSub (fun P => R P * (R P)ᴴ)) :
    ∑ P, ‖hs (Y (ev P z) * R P)‖ ^ 2 ≤ ∑ a, ‖hs (Y a)‖ ^ 2 := by
  classical
  rw [sum_eval ev z (fun a P => ‖hs (Y a * R P)‖ ^ 2)]
  refine sum_le_sum fun a _ => ?_
  simp only [hs_mul_sq, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hs_norm_sq]
  let M := grp ev (fun P => R P * (R P)ᴴ) z a
  change (Y a * M * (Y a)ᴴ).trace.re ≤ ((Y a)ᴴ * Y a).trace.re
  have hM : M ≤ 1 := grp_le hR z a
  have hpos := re_trace_mul_nonneg (posSemidef_conjTranspose_mul_self (Y a))
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hM))
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at hpos
  rw [Matrix.mul_assoc, trace_mul_comm]
  rw [trace_mul_comm ((Y a)ᴴ * Y a) M] at hpos
  simpa only [Matrix.mul_assoc] using sub_nonneg.mp hpos

omit [DecidableEq S] in
private lemma weighted_eX_nonneg (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (z : J → Z)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j)) (ev : L → Z → S)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) {F : L → Matrix n n ℂ} (hF : IsSub F) :
    0 ≤ eX w z A ev X F := by
  refine sum_nonneg fun j _ => mul_nonneg (hw j) (sum_nonneg fun P _ => ?_)
  have h := hs_proj_trace (Y := X) (compl_herm ((hA j).1 (ev P (z j))).1)
    (compl_sq ((hA j).1 (ev P (z j))).2) (hF.1 P)
  rw [hX.eq] at h
  rw [← h]
  positivity

private lemma hMiss_nonneg {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {F : L → Matrix n n ℂ} (hF : IsSub F) : 0 ≤ hMiss X F := by
  have hM : (1 - ∑ P, F P).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hF.2)
  have hn := (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same X).trace_nonneg).1
  rw [hX.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul,
    trace_sub, trace_sum, Complex.sub_re, Complex.re_sum] at hn
  exact hn

private lemma hMiss_zero (X : Matrix n n ℂ) {F : L → Matrix n n ℂ} (hF : ∑ P, F P = 1) :
    hMiss X F = 0 := by
  rw [hMiss, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hF, Matrix.mul_one,
    sub_self]

/-- A common block measurement with a deterministic outcome word. The collision condition is
formulated on the sampling law, pointwise in the block and the two outcome words. -/
structure BlockCheck {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    (A : J → S → Matrix n n ℂ) (ev : L → Z → S) (χ : ℝ) (T G : Type*)
    [Fintype G] [DecidableEq T] where
  block : K → T
  effect : T → G → Matrix n n ℂ
  localWord : G → Z → S
  measurement : ∀ b, IsProjMeas (effect b)
  orthogonal : ∀ b g g', g ≠ g' → effect b g * effect b g' = 0
  atCommon : ∀ k a, A (c.common k) a = grp localWord (effect (block k)) (z (c.common k)) a
  atCheck : ∀ k a, A (c.check k) a = grp localWord (effect (block k)) (z (c.check k)) a
  collision : ∀ (b : T) (g : G) (P : L), effect b g ≠ 0 →
    (∑ k, c.mass k * (if block k = b ∧ localWord g (z (c.common k)) ≠ ev P (z (c.common k)) ∧
      localWord g (z (c.check k)) = ev P (z (c.check k)) then (1 : ℝ) else 0)) ≤
      χ * ∑ k, c.mass k * (if block k = b ∧ localWord g (z (c.common k)) ≠
        ev P (z (c.common k)) then (1 : ℝ) else 0)

omit [Fintype n] [Fintype S] in
private lemma group_compl (g : G → Z → S) {E : G → Matrix n n ℂ}
    (hE : ∑ v, E v = 1) (x : Z) (a : S) :
    1 - grp g E x a = ∑ v, if g v x ≠ a then E v else 0 := by
  rw [← hE, grp, ← sum_filter_add_sum_filter_not univ (fun v => g v x = a),
    add_sub_cancel_left, sum_filter]

omit [Fintype S] in
private lemma group_two (g : G → Z → S) {E : G → Matrix n n ℂ} (hE : IsProjMeas E)
    (horth : ∀ u v, u ≠ v → E u * E v = 0) (x z : Z) (a b : S) :
    (1 - grp g E x a) * grp g E z b =
      ∑ v, if g v x ≠ a ∧ g v z = b then E v else 0 := by
  classical
  rw [group_compl g hE.2, Matrix.sum_mul]
  refine sum_congr rfl fun v _ => ?_
  simp only [grp, sum_filter]
  rw [Matrix.mul_sum]
  rw [Finset.sum_eq_single v]
  · by_cases hx : g v x = a <;> by_cases hz : g v z = b <;>
      simp [hx, hz, (hE.1 v).2]
  · intro u _ huv
    by_cases hx : g v x = a <;> by_cases hz : g u z = b <;> simp [hx, hz, horth v u huv.symm]
  · simp


omit [Finite T] in
private lemma weighted_outcomes [Fintype T] (mass : K → ℝ) (block : K → T)
    (pass : K → G → L → Prop) [∀ k g P, Decidable (pass k g P)] (p : T → G → L → ℝ) :
    (∑ k, mass k * ∑ P, ∑ g, if pass k g P then p (block k) g P else 0) =
      ∑ P, ∑ g, ∑ b, (∑ k, mass k * (if block k = b ∧ pass k g P then (1 : ℝ) else 0)) *
        p b g P := by
  classical
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset T))]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (block k)]
  · by_cases h : pass k g P <;> simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [DecidableEq n] in
private lemma trace_outcomes
    (select : G → Prop) [DecidablePred select] (E : G → Matrix n n ℂ) (X F : Matrix n n ℂ) :
    ((∑ g, if select g then E g else 0) * X * F * X).trace.re =
      ∑ g, if select g then (E g * X * F * X).trace.re else 0 := by
  classical
  simp only [Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : select g <;> simp [h]

omit [Fintype S] in
private lemma same_block_bound {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    {A : J → S → Matrix n n ℂ} {ev : L → Z → S} {χ : ℝ}
    (d : BlockCheck c A ev χ T G) {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {F : L → Matrix n n ℂ} (hF : IsSub F) :
    ∑ k, c.mass k * ∑ P,
      ‖hs ((1 - A (c.common k) (ev P (z (c.common k)))) *
        A (c.check k) (ev P (z (c.check k))) * X * CFC.sqrt (F P))‖ ^ 2 ≤
      χ * eX w z A ev X F := by
  classical
  let _ := Fintype.ofFinite T
  set p := fun b g P => (d.effect b g * X * F P * X).trace.re with hp
  have hp0 : ∀ b g P, 0 ≤ p b g P := fun b g P => by
    have h := hs_proj_trace (Y := X) ((d.measurement b).1 g).1 ((d.measurement b).1 g).2 (hF.1 P)
    rw [hX.eq] at h
    change 0 ≤ (d.effect b g * X * F P * X).trace.re
    rw [← h]
    positivity
  let bad : K → G → L → Prop :=
    fun k g P => d.localWord g (z (c.common k)) ≠ ev P (z (c.common k))
  let mixed : K → G → L → Prop :=
    fun k g P => bad k g P ∧ d.localWord g (z (c.check k)) = ev P (z (c.check k))
  have hleft : ∀ k P,
      ‖hs ((1 - A (c.common k) (ev P (z (c.common k)))) *
        A (c.check k) (ev P (z (c.check k))) * X * CFC.sqrt (F P))‖ ^ 2 =
      ∑ g, if mixed k g P then p (d.block k) g P else 0 := by
    intro k P
    let Q : Matrix n n ℂ := (1 - A (c.common k) (ev P (z (c.common k)))) *
        A (c.check k) (ev P (z (c.check k)))
    have hQ : Q = ∑ g, if mixed k g P then d.effect (d.block k) g else 0 := by
      dsimp only [Q, mixed, bad]
      rw [d.atCommon, d.atCheck]
      exact group_two d.localWord (d.measurement _) (d.orthogonal _) _ _ _ _
    have hQh : Qᴴ = Q := by
      rw [hQ, conjTranspose_sum]
      refine sum_congr rfl fun g _ => ?_
      by_cases h : mixed k g P <;> simp [h, ((d.measurement _).1 g).1]
    have hQ2 : Q * Q = Q := by
      rw [hQ, Matrix.sum_mul]
      refine sum_congr rfl fun g _ => ?_
      by_cases hg : mixed k g P
      · rw [ite_eq_left hg, Matrix.mul_sum, Finset.sum_eq_single g]
        · rw [ite_eq_left hg, ((d.measurement _).1 g).2]
        · intro v _ hv
          by_cases h : mixed k v P <;> simp [h, d.orthogonal _ g v hv.symm]
        · simp
      · simp [hg]
    change ‖hs (Q * X * CFC.sqrt (F P))‖ ^ 2 = _
    rw [hs_proj_trace hQh hQ2 (hF.1 P), hX.eq, hQ]
    exact trace_outcomes (mixed k · P) _ _ _
  have hright : ∀ k P,
      ((1 - A (c.common k) (ev P (z (c.common k)))) * X * F P * X).trace.re =
      ∑ g, if bad k g P then p (d.block k) g P else 0 := by
    intro k P
    rw [d.atCommon, group_compl d.localWord (d.measurement _).2]
    exact trace_outcomes (bad k · P) _ _ _
  have hw : ∑ k, c.mass k * ∑ P,
      ((1 - A (c.common k) (ev P (z (c.common k)))) * X * F P * X).trace.re =
      eX w z A ev X F :=
    c.commonLaw (fun j => ∑ P, ((1 - A j (ev P (z j))) * X * F P * X).trace.re)
  rw [← hw, ← show (∑ k, c.mass k * ∑ P, ∑ g, if bad k g P then p (d.block k) g P else 0) =
    ∑ k, c.mass k * ∑ P,
      ((1 - A (c.common k) (ev P (z (c.common k)))) * X * F P * X).trace.re by
      simp only [hright], Finset.sum_congr rfl (fun k _ => congrArg (c.mass k * ·)
        (Finset.sum_congr rfl fun P _ => hleft k P)),
    weighted_outcomes, weighted_outcomes]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun P _ => sum_le_sum fun g _ => sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  by_cases hg : d.effect b g = 0
  · simp [hp, hg]
  · exact mul_le_mul_of_nonneg_right (d.collision b g P hg) (hp0 b g P)

omit [DecidableEq S] in
private lemma check_norm_eq {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j)) {B : Z → S → Matrix n n ℂ}
    (hB : ∀ z, IsProjMeas (B z)) (ev : L → Z → S) {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {F : L → Matrix n n ℂ} (hF : IsSub F) :
    ∑ k, c.mass k * ∑ P, ‖hs ((1 - A (c.old k) (ev P (z (c.old k)))) *
      X * B (z (c.check k)) (ev P (z (c.check k))) * CFC.sqrt (F P))‖ ^ 2 =
      eX w z A ev X (filt w z B ev F) := by
  let f := fun j pt => ∑ P, ((1 - A j (ev P (z j))) * X *
    (B pt (ev P pt) * F P * B pt (ev P pt)) * X).trace.re
  have hnorm : ∀ j pt P, ‖hs ((1 - A j (ev P (z j))) * X * B pt (ev P pt) *
      CFC.sqrt (F P))‖ ^ 2 =
      ((1 - A j (ev P (z j))) * X * (B pt (ev P pt) * F P * B pt (ev P pt)) * X).trace.re := by
    intro j pt P
    rw [Matrix.mul_assoc (1 - A j _), hs_proj_trace (compl_herm ((hA j).1 _).1)
      (compl_sq ((hA j).1 _).2) (hF.1 P)]
    simp only [conjTranspose_mul, hX.eq, ((hB pt).1 (ev P pt)).1, Matrix.mul_assoc]
  simp only [hnorm]
  change ∑ k, c.mass k * f (c.old k) (z (c.check k)) = _
  rw [c.independent f]
  unfold eX filt f
  refine sum_congr rfl fun j _ => congrArg (w j * ·) ?_
  simp only [Finset.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_sum, trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
  rw [Finset.sum_comm]

omit [DecidableEq S] in
private lemma swap_blocks {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    (A : J → S → Matrix n n ℂ) {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsProjMeas (B z))
    (ev : L → Z → S) (X : Matrix n n ℂ) {F : L → Matrix n n ℂ} (hF : IsSub F) :
    ∑ k, c.mass k * ∑ P, ‖hs ((A (c.common k) (ev P (z (c.common k))) -
      A (c.old k) (ev P (z (c.old k)))) * X * B (z (c.check k)) (ev P (z (c.check k))) *
        CFC.sqrt (F P))‖ ^ 2 ≤ 4 * dAB w z A B X := by
  classical
  have hgroup : ∀ k, ∑ P, ‖hs ((A (c.common k) (ev P (z (c.common k))) -
      A (c.old k) (ev P (z (c.old k)))) * X * B (z (c.check k)) (ev P (z (c.check k))) *
        CFC.sqrt (F P))‖ ^ 2 ≤ ∑ a, ‖hs ((A (c.common k) a - A (c.old k) a) * X)‖ ^ 2 := by
    intro k
    let y := z (c.check k)
    let R := fun P => B y (ev P y) * CFC.sqrt (F P)
    have hR : ∀ P, R P * (R P)ᴴ = B y (ev P y) * F P * B y (ev P y) := fun P => by
      simp only [R, conjTranspose_mul, ((hB y).1 _).1]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt (F P)), hs_sqrt_gram (hF.1 P)]
      simp only [Matrix.mul_assoc]
    have hRS : IsSub (fun P => R P * (R P)ᴴ) := by
      simp only [hR]
      exact point_sub hB ev hF y
    rw [c.samePoint k]
    simpa only [R, Matrix.mul_assoc] using sum_hs_group_le ev (z (c.common k))
      (fun a => (A (c.common k) a - A (c.old k) a) * X) R hRS
  have hcost : ∀ k a, ‖hs ((A (c.common k) a - A (c.old k) a) * X)‖ ^ 2 ≤
      2 * ‖hs (A (c.common k) a * X - X * B (z (c.common k)) a)‖ ^ 2 +
        2 * ‖hs (A (c.old k) a * X - X * B (z (c.old k)) a)‖ ^ 2 := by
    intro k a
    let M := A (c.common k) a * X - X * B (z (c.common k)) a
    let N := A (c.old k) a * X - X * B (z (c.old k)) a
    have hsplit : (A (c.common k) a - A (c.old k) a) * X = M - N := by
      rw [Matrix.sub_mul]
      simp only [M, N, c.samePoint k]
      abel
    rw [hsplit]
    change ‖hs M - hs N‖ ^ 2 ≤ 2 * ‖hs M‖ ^ 2 + 2 * ‖hs N‖ ^ 2
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (hs M) (hs N)) 2
    nlinarith [sq_nonneg (‖hs M‖ - ‖hs N‖)]
  let f := fun j => ∑ a, ‖hs (A j a * X - X * B (z j) a)‖ ^ 2
  calc _ ≤ ∑ k, c.mass k * ∑ a, ‖hs ((A (c.common k) a - A (c.old k) a) * X)‖ ^ 2 :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hgroup k) (c.nonneg k)
    _ ≤ ∑ k, c.mass k * ∑ a, (2 * ‖hs (A (c.common k) a * X - X * B (z (c.common k)) a)‖ ^ 2 +
          2 * ‖hs (A (c.old k) a * X - X * B (z (c.old k)) a)‖ ^ 2) :=
        sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hcost k a) (c.nonneg k)
    _ = 4 * dAB w z A B X := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        change ∑ k, c.mass k * (2 * f (c.common k) + 2 * f (c.old k)) = _
        simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (c.mass _) 2, ← Finset.mul_sum]
        rw [c.commonLaw f, c.oldLaw f]
        change 2 * dAB w z A B X + 2 * dAB w z A B X = _
        ring

omit [DecidableEq S] in
private lemma swap_check {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j)) (B : Z → S → Matrix n n ℂ)
    (ev : L → Z → S) (X : Matrix n n ℂ) {F : L → Matrix n n ℂ} (hF : IsSub F) :
    ∑ k, c.mass k * ∑ P, ‖hs ((1 - A (c.common k) (ev P (z (c.common k)))) *
      (X * B (z (c.check k)) (ev P (z (c.check k))) -
        A (c.check k) (ev P (z (c.check k))) * X) * CFC.sqrt (F P))‖ ^ 2 ≤
      dAB w z A B X := by
  classical
  let f := fun j => ∑ a, ‖hs (A j a * X - X * B (z j) a)‖ ^ 2
  rw [dAB, ← c.checkLaw f]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (c.nonneg k)
  let Y := fun a => X * B (z (c.check k)) a - A (c.check k) a * X
  calc _ ≤ ∑ P, ‖hs (Y (ev P (z (c.check k))) * CFC.sqrt (F P))‖ ^ 2 := by
        refine sum_le_sum fun P _ => ?_
        rw [Matrix.mul_assoc]
        exact hs_left_proj_le (compl_herm ((hA (c.common k)).1 _).1)
          (compl_sq ((hA (c.common k)).1 _).2)
    _ ≤ ∑ a, ‖hs (Y a)‖ ^ 2 := by
        refine sum_hs_group_le ev _ Y _ ?_
        simpa only [hs_sqrt_gram (hF.1 _)] using hF
    _ = f (c.check k) := by
        refine sum_congr rfl fun a _ => ?_
        have heq : Y a = -(A (c.check k) a * X - X * B (z (c.check k)) a) := by
          simp only [Y]; abel
        rw [heq]
        change ‖-hs (A (c.check k) a * X - X * B (z (c.check k)) a)‖ ^ 2 = _
        rw [norm_neg]

/-- **Lemma 5.1, retained error.** This is the weighted Hilbert–Schmidt inequality after the
two swaps, with `dAB = 2δ`. -/
theorem filter_sqrt_error {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j)) {B : Z → S → Matrix n n ℂ}
    (hB : ∀ z, IsProjMeas (B z)) {ev : L → Z → S} {χ : ℝ} (d : BlockCheck c A ev χ T G)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) {F : L → Matrix n n ℂ} (hF : IsSub F) :
    √(eX w z A ev X (filt w z B ev F)) ≤
      √(χ * eX w z A ev X F) + √(4 * dAB w z A B X) + √(dAB w z A B X) := by
  let U := fun k P => (1 - A (c.old k) (ev P (z (c.old k)))) *
    X * B (z (c.check k)) (ev P (z (c.check k))) * CFC.sqrt (F P)
  let V := fun k P => (1 - A (c.common k) (ev P (z (c.common k)))) *
    X * B (z (c.check k)) (ev P (z (c.check k))) * CFC.sqrt (F P)
  let W := fun k P => (1 - A (c.common k) (ev P (z (c.common k)))) *
    A (c.check k) (ev P (z (c.check k))) * X * CFC.sqrt (F P)
  let lift := fun (H : K → L → Matrix n n ℂ) =>
    vecList fun i : K × L => ((√(c.mass i.1) : ℝ) : ℂ) • H i.1 i.2
  have hnorm : ∀ H, ‖lift H‖ ^ 2 = ∑ k, c.mass k * ∑ P, ‖hs (H k P)‖ ^ 2 := by
    intro H
    simp only [lift, norm_vecList_weighted (fun i : K × L => c.mass i.1)
      (fun i => c.nonneg i.1), Fintype.sum_prod_type, ← Finset.mul_sum]
  have hdiff : ∀ H H', lift H - lift H' = lift (fun k P => H k P - H' k P) := by
    intro H H'
    simp only [lift, smul_sub]
    rfl
  have hu : ‖lift U‖ ^ 2 = eX w z A ev X (filt w z B ev F) :=
    (hnorm _).trans (check_norm_eq c hA hB ev hX hF)
  have hw : ‖lift W‖ ^ 2 ≤ χ * eX w z A ev X F :=
    (hnorm _).le.trans (same_block_bound c d hX hF)
  have huv : ‖lift U - lift V‖ ^ 2 ≤ 4 * dAB w z A B X := by
    rw [hdiff U V, hnorm (fun k P => U k P - V k P)]
    simpa only [U, V, ← Matrix.sub_mul, sub_sub_sub_cancel_left] using
      swap_blocks c A hB ev X hF
  have hvw : ‖lift V - lift W‖ ^ 2 ≤ dAB w z A B X := by
    rw [hdiff V W, hnorm (fun k P => V k P - W k P)]
    have heq : ∀ k P, V k P - W k P =
        (1 - A (c.common k) (ev P (z (c.common k)))) *
          (X * B (z (c.check k)) (ev P (z (c.check k))) -
            A (c.check k) (ev P (z (c.check k))) * X) * CFC.sqrt (F P) := by
      intro k P
      simp only [V, W, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    simp only [heq]
    exact swap_check c hA B ev X hF
  have htri : ‖lift U‖ ≤ ‖lift W‖ + ‖lift U - lift V‖ + ‖lift V - lift W‖ := by
    nth_rw 1 [show lift U = lift W + (lift U - lift V) + (lift V - lift W) by abel]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [← hu, Real.sqrt_sq (norm_nonneg _)]
  exact htri.trans (add_le_add (add_le_add (Real.le_sqrt_of_sq_le hw)
    (Real.le_sqrt_of_sq_le huv)) (Real.le_sqrt_of_sq_le hvw))

/-- Both bounds of Lemma 5.1. The filtering operation is the actual sandwich average. -/
theorem filter {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) {z : J → Z}
    (c : Coupling w z K) {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsProjMeas (B z)) {ev : L → Z → S}
    {χ δ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2) (d : BlockCheck c A ev χ T G)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (hAB : dAB w z A B X = 2 * δ)
    {F : L → Matrix n n ℂ} (hF : IsSub F) :
    IsSub (filt w z B ev F) ∧
      √(hMiss X (filt w z B ev F)) ≤ √(hMiss X F + eX w z A ev X F) + √(2 * δ) ∧
      eX w z A ev X (filt w z B ev F) ≤ 3 / 4 * eX w z A ev X F + 60 * δ := by
  have hδ : 0 ≤ δ := by
    have hpos : 0 ≤ dAB w z A B X := sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
    linarith
  obtain ⟨hF', hfirst⟩ := filter_first w hw hw1 z hA hB ev hX hF
  have hsecond := filter_sqrt_error c hA hB d hX hF
  rw [hAB, show 4 * (2 * δ) = 8 * δ by ring] at hsecond
  refine ⟨hF', hAB ▸ hfirst, Tensor.filter_error hχ0 hχ
    (weighted_eX_nonneg w hw z hA ev hX hF) (weighted_eX_nonneg w hw z hA ev hX hF') hδ hsecond⟩

/-- `F_k` is obtained by performing the point check `k` times. -/
noncomputable def iterate (w : J → ℝ) (z : J → Z) (B : Z → S → Matrix n n ℂ)
    (ev : L → Z → S) (F : L → Matrix n n ℂ) : ℕ → L → Matrix n n ℂ
  | 0 => F
  | k + 1 => filt w z B ev (iterate w z B ev F k)

/-- **Equation `eq:iter` at operator level.** Start with any complete measurement and use its
actual error as the initial value `r` (the source chooses a minimizer). -/
theorem iterated_filter {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    {z : J → Z} (c : Coupling w z K) {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsProjMeas (B z)) {ev : L → Z → S}
    {χ δ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2) (d : BlockCheck c A ev χ T G)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (hAB : dAB w z A B X = 2 * δ)
    {F : L → Matrix n n ℂ} (hF : ∀ P, (F P).PosSemidef) (hF1 : ∑ P, F P = 1) (k : ℕ) :
    IsSub (iterate w z B ev F k) ∧
      eX w z A ev X (iterate w z B ev F k) ≤
        (3 / 4) ^ k * eX w z A ev X F + 240 * δ ∧
      hMiss X (iterate w z B ev F k) ≤
        8 * eX w z A ev X F + (480 * k + 4 * k ^ 2) * δ := by
  let seq := iterate w z B ev F
  have hs : ∀ j, IsSub (seq j) := by
    intro j
    induction j with
    | zero => exact ⟨hF, hF1.le⟩
    | succ j ih => exact (filter_first w hw hw1 z hA hB ev hX ih).1
  have hδ : 0 ≤ δ := by
    have hpos : 0 ≤ dAB w z A B X := sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
    linarith
  have hstep := fun j => filter hw hw1 c hA hB hχ0 hχ d hX hAB (hs j)
  exact ⟨hs k, Tensor.iter_bounds (weighted_eX_nonneg w hw z hA ev hX (hs 0)) hδ
    (fun j => eX w z A ev X (seq j)) (fun j => hMiss X (seq j)) rfl (hMiss_zero X hF1)
    (fun j => weighted_eX_nonneg w hw z hA ev hX (hs j)) (fun j => hMiss_nonneg hX (hs j))
    (fun j => (hstep j).2.2) (fun j => (hstep j).2.1) k⟩


section PairLaw

variable [Fintype Z] [DecidableEq Z] {μ : Finset Z → ℝ}

/-- The joint probability of a block and a uniformly chosen point on that block. -/
noncomputable def queryWeight (μ : Finset Z → ℝ) (j : Finset Z × Z) : ℝ :=
  μ j.1 * ((if j.2 ∈ j.1 then (1 : ℝ) else 0) / j.1.card)

/-- The block-point law is nonnegative. -/
lemma query_nonneg (hμ : IsPairLaw μ) (j : Finset Z × Z) : 0 ≤ queryWeight μ j := by
  unfold queryWeight
  exact mul_nonneg (hμ.nonneg _) (div_nonneg (by split <;> norm_num) (by positivity))

/-- The block-point law has total mass one. -/
lemma query_sum (hμ : IsPairLaw μ) : ∑ j, queryWeight μ j = 1 := by
  rw [Fintype.sum_prod_type, ← hμ.sum_eq_one]
  refine sum_congr rfl fun b _ => ?_
  simp only [queryWeight, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_boole]
  have hfilter : (univ.filter fun z => z ∈ b) = b := by ext z; simp
  rw [hfilter]
  by_cases hb : μ b = 0
  · simp [hb]
  · have hc : (b.card : ℝ) ≠ 0 := by
      exact_mod_cast (show b.card ≠ 0 by have := hμ.two_le_of_ne_zero b hb; omega)
    rw [div_self hc, mul_one]

private lemma cond_nonneg (hμ : IsPairLaw μ) (b : Finset Z) (x z : Z) :
    0 ≤ condZ (Fintype.card Z) b x z := by
  have hn : (1 : ℝ) ≤ Fintype.card Z := by
    exact_mod_cast (show 1 ≤ Fintype.card Z by have := hμ.two_le_card; omega)
  unfold condZ
  by_cases hz : z ∈ b ∧ z ≠ x
  · have hb : (1 : ℝ) ≤ b.card := by exact_mod_cast card_pos.mpr ⟨z, hz.1⟩
    rw [ite_eq_left hz]
    exact add_nonneg (div_nonneg (by split <;> norm_num) (by positivity))
      (mul_nonneg (sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le zero_lt_one hn))
        (div_nonneg zero_le_one (sub_nonneg.mpr hb)))
  · simp only [hz, ite_false, zero_div, mul_zero, add_zero]
    exact div_nonneg (by split <;> norm_num) (by positivity)

private noncomputable def kernel (μ : Finset Z → ℝ) (b : Finset Z) (x z : Z) : ℝ :=
  queryWeight μ (b, x) * condZ (Fintype.card Z) b x z

private lemma kernel_comm (b : Finset Z) (x z : Z) : kernel μ b x z = kernel μ b z x := by
  by_cases h : z = x
  · subst z; rfl
  · have h' : x ≠ z := Ne.symm h
    by_cases hx : x ∈ b <;> by_cases hz : z ∈ b <;>
      simp [kernel, queryWeight, condZ, h, h', hx, hz]

private lemma kernel_col (hμ : IsPairLaw μ) (b : Finset Z) (z : Z) :
    ∑ x, kernel μ b x z = queryWeight μ (b, z) := by
  unfold kernel queryWeight
  simp only [mul_assoc, ← Finset.mul_sum]
  by_cases h : μ b = 0
  · simp [h]
  by_cases hz : z ∈ b
  · have hn : 0 < Fintype.card Z := by have := hμ.two_le_card; omega
    congr 1
    rw [ite_eq_left hz, ← sum_condZ_eq hn (hμ.two_le_of_ne_zero b h) hz]
    rw [← show (univ.filter (fun x => x ∈ b)) = b by ext x; simp, Finset.sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ b <;> simp [hx]
  · simp only [hz, ite_false, zero_div, mul_zero]
    refine mul_eq_zero.mpr (Or.inr (sum_eq_zero fun x _ => ?_))
    by_cases hx : x ∈ b
    · have hzx : z ≠ x := fun he => hz (he.symm ▸ hx)
      simp [condZ, hz, hzx, hx]
    · simp [hx]

private lemma kernel_row (hμ : IsPairLaw μ) (b : Finset Z) (x : Z) :
    ∑ z, kernel μ b x z = queryWeight μ (b, x) := by
  simp_rw [kernel_comm (μ := μ) b x]
  exact kernel_col hμ b x

/-- The coupled four-tuple `(S,x,T,z)`. This is a finite implementation of the sampling from
Lemma `lem:pair`, followed by resampling the old query conditionally on its point. -/
abbrev CheckIndex (Z : Type*) := Finset Z × Z × Finset Z × Z

private noncomputable def massOf (μ : Finset Z → ℝ) (i : CheckIndex Z) : ℝ :=
  queryWeight μ (i.1, i.2.1) *
    ((Fintype.card Z : ℝ) * kernel μ i.2.2.1 i.2.1 i.2.2.2)

private lemma massOf_nonneg (hμ : IsPairLaw μ) (i : CheckIndex Z) : 0 ≤ massOf μ i := by
  have hq := query_nonneg hμ (i.1, i.2.1)
  have hk := mul_nonneg (query_nonneg hμ (i.2.2.1, i.2.1))
    (cond_nonneg hμ i.2.2.1 i.2.1 i.2.2.2)
  exact mul_nonneg hq (mul_nonneg (by positivity) hk)

private lemma mass_sum_old_block (hμ : IsPairLaw μ) (x : Z) (b : Finset Z) (z : Z) :
    ∑ s, massOf μ (s, x, b, z) = kernel μ b x z := by
  unfold massOf
  simp only [← Finset.sum_mul]
  rw [show (∑ s, queryWeight μ (s, x)) = 1 / Fintype.card Z from hμ.marginal_eq x]
  have hn : (Fintype.card Z : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card Z ≠ 0 by have := hμ.two_le_card; omega)
  field_simp

private lemma mass_joint (hμ : IsPairLaw μ) (s : Finset Z) (x z : Z) :
    ∑ b, massOf μ (s, x, b, z) = queryWeight μ (s, x) * (1 / Fintype.card Z) := by
  unfold massOf
  simp only [← Finset.mul_sum]
  have h := hμ.sampleProb_eq x z
  change ∑ b, kernel μ b x z = _ at h
  rw [h]
  have hn : (Fintype.card Z : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card Z ≠ 0 by have := hμ.two_le_card; omega)
  field_simp

/-- Appendix B supplies all three marginals and the product law needed to move the operators. -/
@[no_expose] noncomputable def pairCoupling (hμ : IsPairLaw μ) :
    Coupling (queryWeight μ) Prod.snd (CheckIndex Z) where
  mass := massOf μ
  nonneg := massOf_nonneg hμ
  old i := (i.1, i.2.1)
  common i := (i.2.2.1, i.2.1)
  check i := (i.2.2.1, i.2.2.2)
  samePoint _ := rfl
  oldLaw f := by
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
    simp only [← Finset.sum_mul]
    set a : ℝ := 1 / Fintype.card Z
    have ha : ∑ _ : Z, a = 1 := by
      simp only [sum_const, card_univ, nsmul_eq_mul, a]
      have hn : (Fintype.card Z : ℝ) ≠ 0 := by
        exact_mod_cast (show Fintype.card Z ≠ 0 by have := hμ.two_le_card; omega)
      field_simp
    rw [Finset.sum_comm (s := (univ : Finset (Finset Z))), sum_congr rfl
      (fun z _ => mass_joint hμ s x z), ← Finset.mul_sum, ha, mul_one]
  commonLaw f := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hm : (∑ x : Z, ∑ s : Finset Z, ∑ b : Finset Z, ∑ z : Z,
        massOf μ (s, x, b, z) * f (b, x)) =
        ∑ x : Z, ∑ b : Finset Z, ∑ s : Finset Z, ∑ z : Z,
          massOf μ (s, x, b, z) * f (b, x) :=
      sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hm, Finset.sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    calc (∑ z, ∑ s, massOf μ (s, x, b, z) * f (b, x)) =
        ∑ z, kernel μ b x z * f (b, x) := by
          refine sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_mul, mass_sum_old_block hμ]
      _ = _ := by rw [← Finset.sum_mul, kernel_row hμ]
  checkLaw f := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hm : (∑ x : Z, ∑ s : Finset Z, ∑ b : Finset Z, ∑ z : Z,
        massOf μ (s, x, b, z) * f (b, z)) =
        ∑ x : Z, ∑ b : Finset Z, ∑ s : Finset Z, ∑ z : Z,
          massOf μ (s, x, b, z) * f (b, z) :=
      sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hm, Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have hm' : (∑ x : Z, ∑ s : Finset Z, ∑ z : Z, massOf μ (s, x, b, z) * f (b, z)) =
        ∑ x : Z, ∑ z : Z, ∑ s : Finset Z, massOf μ (s, x, b, z) * f (b, z) :=
      sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hm', Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    calc (∑ x, ∑ s, massOf μ (s, x, b, z) * f (b, z)) =
        ∑ x, kernel μ b x z * f (b, z) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul, mass_sum_old_block hμ]
      _ = _ := by rw [← Finset.sum_mul, kernel_col hμ]
  independent f := by
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm (s := (univ : Finset (Finset Z)))]
    conv_rhs =>
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, mass_joint hμ]
    calc queryWeight μ (s, x) * (1 / Fintype.card Z) * f (s, x) z =
        (queryWeight μ (s, x) * f (s, x) z) * ∑ b, queryWeight μ (b, z) := by
          rw [show (∑ b, queryWeight μ (b, z)) = (1 : ℝ) / Fintype.card Z from hμ.marginal_eq z]
          ring
      _ = _ := by simp only [Finset.mul_sum]; exact sum_congr rfl fun b _ => by ring

/-- After discarding the check point, the fresh block is an independent draw from the
conditional law given the old point. -/
theorem pairCoupling_freshLaw (hμ : IsPairLaw μ) (f : (Finset Z × Z) → (Finset Z × Z) → ℝ) :
    (∑ k : CheckIndex Z, (pairCoupling hμ).mass k *
      f ((pairCoupling hμ).old k) ((pairCoupling hμ).common k)) =
      ∑ s : Finset Z, ∑ x : Z, queryWeight μ (s, x) *
        ∑ b : Finset Z, ((Fintype.card Z : ℝ) * queryWeight μ (b, x)) * f (s, x) (b, x) := by
  simp only [pairCoupling, massOf, Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  have he : (∑ z, kernel μ b x z * f (s, x) (b, x)) =
      queryWeight μ (b, x) * f (s, x) (b, x) := by
    rw [← Finset.sum_mul, kernel_row hμ]
  rw [he]

omit [Fintype S] in
private lemma kernel_agree (hμ : IsPairLaw μ) (b : Finset Z) (x : Z)
    {χ : ℝ} (hχ : 0 ≤ χ) {g p : Z → S} (hbad : g x ≠ p x)
    (hag : μ b ≠ 0 → x ∈ b →
      ((b.filter fun z => g z = p z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1)) :
    ∑ z, kernel μ b x z * (if g z = p z then (1 : ℝ) else 0) ≤
      χ * ∑ z, kernel μ b x z := by
  rw [kernel_row hμ]
  unfold kernel
  simp only [mul_assoc, ← Finset.mul_sum]
  by_cases hb : μ b = 0
  · simp [queryWeight, hb]
  by_cases hx : x ∈ b
  · have hn : 0 < Fintype.card Z := by have := hμ.two_le_card; omega
    have h := agreement_prob_le hn (hμ.two_le_of_ne_zero b hb) hbad (hag hb hx)
    have hbnd : (1 - 1 / (Fintype.card Z : ℝ)) * χ ≤ χ := by
      have hh : 1 - 1 / (Fintype.card Z : ℝ) ≤ 1 := by
        have : 0 ≤ 1 / (Fintype.card Z : ℝ) := by positivity
        linarith
      simpa using mul_le_mul_of_nonneg_right hh hχ
    rw [mul_comm χ]
    exact mul_le_mul_of_nonneg_left (h.trans hbnd) (query_nonneg hμ _)
  · simp [queryWeight, hx]

/-- Construct the common-block data from projective block measurements and the local distance
bound of the code. Only outcomes in the support of the block measurement need be legal. -/
@[no_expose] def pairBlockCheck (hμ : IsPairLaw μ) (E : Finset Z → G → Matrix n n ℂ)
    (hE : ∀ b, IsProjMeas (E b)) (horth : ∀ b g g', g ≠ g' → E b g * E b g' = 0)
    (loc : G → Z → S) (ev : L → Z → S) {χ : ℝ} (hχ : 0 ≤ χ)
    (hlegal : ∀ b g P x, μ b ≠ 0 → E b g ≠ 0 → x ∈ b → loc g x ≠ ev P x →
      ((b.filter fun z => loc g z = ev P z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1)) :
    BlockCheck (pairCoupling hμ) (fun j => grp loc (E j.1) j.2) ev χ (Finset Z) G where
  block i := i.2.2.1
  effect := E
  localWord := loc
  measurement := hE
  orthogonal := horth
  atCommon _ _ := rfl
  atCheck _ _ := rfl
  collision b g P hg := by
    simp only [pairCoupling, Fintype.sum_prod_type, Finset.mul_sum]
    refine sum_le_sum fun s _ => sum_le_sum fun x _ => sum_le_sum fun t _ => ?_
    by_cases ht : t = b
    · subst t
      change (∑ z : Z, massOf μ (s, x, b, z) *
        (if b = b ∧ loc g x ≠ ev P x ∧ loc g z = ev P z then (1 : ℝ) else 0)) ≤
          ∑ z : Z, χ * (massOf μ (s, x, b, z) *
            (if b = b ∧ loc g x ≠ ev P x then (1 : ℝ) else 0))
      by_cases hx : loc g x ≠ ev P x
      · simp only [true_and]
        let c := queryWeight μ (s, x) * (Fintype.card Z : ℝ)
        calc _ = c * ∑ z, kernel μ b x z * (if loc g z = ev P z then (1 : ℝ) else 0) := by
              simp only [Finset.mul_sum, c, massOf, mul_assoc]
              exact sum_congr rfl fun z _ => by
                by_cases hz : loc g z = ev P z <;> simp [hx, hz]
          _ ≤ c * (χ * ∑ z, kernel μ b x z) := mul_le_mul_of_nonneg_left
              (kernel_agree hμ b x hχ hx (fun hm hx' => hlegal b g P x hm hg hx' hx))
              (mul_nonneg (query_nonneg hμ (s, x)) (by positivity))
          _ = _ := by
              simp only [Finset.mul_sum]
              exact sum_congr rfl fun z _ => by simp [c, massOf, hx]; ring
      · simp [hx]
    · simp [ht]

omit [Fintype Z] [DecidableEq Z] in
private lemma grouped_projection (loc : G → Z → S) {E : G → Matrix n n ℂ}
    (hE : IsProjMeas E) (horth : ∀ g g', g ≠ g' → E g * E g' = 0) (x : Z) :
    IsProjMeas (grp loc E x) := by
  refine ⟨fun a => ⟨?_, ?_⟩, (grp_sum loc E x).trans hE.2⟩
  · simp only [grp, conjTranspose_sum, fun g => (hE.1 g).1]
  · rw [grp, Matrix.sum_mul]
    refine sum_congr rfl fun g hg => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem g hg]
    · exact (hE.1 g).2
    · intro g' _ hgg'
      exact horth g g' hgg'.symm

/-- The operator iteration specialized to the block-sampling law in Appendix B. The local
distance hypothesis is only on the supported, deterministic answers of the block measurement. -/
theorem iterated_filter_pair (hμ : IsPairLaw μ) (E : Finset Z → G → Matrix n n ℂ)
    (hE : ∀ b, IsProjMeas (E b)) (horth : ∀ b g g', g ≠ g' → E b g * E b g' = 0)
    (loc : G → Z → S) (ev : L → Z → S) {χ δ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2)
    (hlegal : ∀ b g P x, μ b ≠ 0 → E b g ≠ 0 → x ∈ b → loc g x ≠ ev P x →
      ((b.filter fun z => loc g z = ev P z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsProjMeas (B z))
    {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (hAB : dAB (queryWeight μ) Prod.snd (fun j => grp loc (E j.1) j.2) B X = 2 * δ)
    {F : L → Matrix n n ℂ} (hF : ∀ P, (F P).PosSemidef) (hF1 : ∑ P, F P = 1) (k : ℕ) :
    let A := fun (j : Finset Z × Z) => grp loc (E j.1) j.2
    let Fk := iterate (queryWeight μ) Prod.snd B ev F k
    let r := eX (queryWeight μ) Prod.snd A ev X F
    IsSub Fk ∧
      eX (queryWeight μ) Prod.snd A ev X Fk ≤ (3 / 4) ^ k * r + 240 * δ ∧
      hMiss X Fk ≤ 8 * r + (480 * k + 4 * k ^ 2) * δ := by
  have hA : ∀ j : Finset Z × Z, IsProjMeas (grp loc (E j.1) j.2) := fun j =>
    grouped_projection loc (hE j.1) (horth j.1) j.2
  exact iterated_filter (query_nonneg hμ) (query_sum hμ) (pairCoupling hμ) hA hB hχ0 hχ
    (pairBlockCheck hμ E hE horth loc ev hχ0 hlegal) hX hAB hF hF1 k

end PairLaw

end Papers.LowTotalDegree.FilterIteration
