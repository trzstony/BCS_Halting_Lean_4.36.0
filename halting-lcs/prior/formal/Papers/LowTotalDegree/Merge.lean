module

public import Papers.LowTotalDegree.PGM
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Lemma 5.2: merging predictors (`tensor-stability`, revised)

Source: revised `tensor-stability.tex`, Section 5, Lemma `lem:merge` and its proof.

## Setting

Coefficient matrices `V ⪰ 0` live in one matrix space. A query `t` (the pair `(S, x)` of the
source) has weight `q_t ≥ 0`, an Alice POVM `A_t` on symbols, and evaluation `ev t : P ↦ P(x)` on
labels. For a POVM `F` on labels, `F[t]` groups it by evaluation, and
`e_V(F) = ∑_t q_t d_V(A_t, F[t])²` with `d` from Lemma 3.1. For projective `A_t` this is the
source's `E_{S,x} ∑_P ‖(I − A_{S,x,P(x)}) V √F_P‖²`. The proof below only needs the `d` form.

## Main results

* `ens_error` — the error of a predictor `M` on the ensemble `ω_P = ∑_i V_i G_{i,P} V_i` is
  `∑_i d_{V_i}(M, G_i[t])²`.
* `minkowski` — weighted Minkowski for a pointwise triangle bound.
* `dsq_eq_offDiag` — for Hermitian `X`, `d_X(M,N)² = ∑_{a ≠ b} ‖√M_a X √N_b‖²_HS`, so `e_V` is
  a squared norm of a linear function of `V`.
* `merge` — **Lemma 5.2**: the pretty good measurement `H` of `ω` satisfies
  `∑_i e_{V_i}(H) ≤ (1+√2)² ∑_i e_i` and
  `e_{∑ a_i V_i}(H) ≤ (∑ a_i²)(1+√2)² ∑_i e_i`, i.e.
  `√e_{∑ a_i V_i}(H) ≤ (1+√2)(∑ a_i²)^{1/2}(∑ e_i)^{1/2}`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Merge

open Matrix Finset Comparison PGM
open scoped MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {L : Type*} [Fintype L]
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : Type*} [Fintype T]

/-- Grouping a family on labels by evaluation at query `t`. -/
def group (ev : T → L → S) (F : L → Matrix n n ℂ) (t : T) (a : S) : Matrix n n ℂ :=
  ∑ P ∈ univ.filter (fun P => ev t P = a), F P

omit [Fintype n] [Fintype T] in
lemma group_isPOVM (ev : T → L → S) {F : L → Matrix n n ℂ} (hF : IsPOVM F) (t : T) :
    IsPOVM (group ev F t) :=
  ⟨fun _ => posSemidef_sum _ fun P _ => hF.1 P, by
    simp only [group]; rw [Finset.sum_fiberwise]; exact hF.2⟩

/-- `e_V(F) = ∑_t q_t d_V(A_t, F[t])²`. -/
noncomputable def eV (q : T → ℝ) (A : T → S → Matrix n n ℂ) (ev : T → L → S)
    (V : Matrix n n ℂ) (F : L → Matrix n n ℂ) : ℝ :=
  ∑ t, q t * dsq V (A t) (group ev F t)

omit [Fintype T] in
/-- The error of a predictor on the merged ensemble. -/
lemma ens_error {I : Type*} [Fintype I] (ev : T → L → S) (V : I → Matrix n n ℂ)
    (G : I → L → Matrix n n ℂ) (hG : ∀ i, ∑ P, G i P = 1) (t : T) (M : S → Matrix n n ℂ) :
    (∑ P, ∑ i, V i * G i P * V i).trace.re -
      ∑ y, (M y * ∑ P ∈ univ.filter (fun P => ev t P = y), ∑ i, V i * G i P * V i).trace.re =
    ∑ i, dsq (V i) M (group ev (G i) t) := by
  have h1 : (∑ P, ∑ i, V i * G i P * V i) = ∑ i, V i * V i := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hG i, Matrix.mul_one]
  have h2 : ∀ y, (M y * ∑ P ∈ univ.filter (fun P => ev t P = y), ∑ i, V i * G i P * V i) =
      ∑ i, M y * V i * group ev (G i) t y * V i := by
    intro y
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [group, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
  simp only [h1, h2, dsq, trace_sum, Complex.re_sum]
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun y i =>
    (M y * V i * group ev (G i) t y * V i).trace.re), ← sum_sub_distrib]

/-- **Weighted Minkowski.** If `0 ≤ z ≤ x + y` pointwise and `w ≥ 0` then
`∑ w z² ≤ (√(∑ w x²) + √(∑ w y²))²`. -/
lemma minkowski {J : Type*} [Fintype J] (w x y z : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hz : ∀ j, 0 ≤ z j) (hxyz : ∀ j, z j ≤ x j + y j) :
    ∑ j, w j * z j ^ 2 ≤ (√(∑ j, w j * x j ^ 2) + √(∑ j, w j * y j ^ 2)) ^ 2 := by
  have hX : 0 ≤ ∑ j, w j * x j ^ 2 := sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hY : 0 ≤ ∑ j, w j * y j ^ 2 := sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hcs : ∑ j, w j * x j * y j ≤ √(∑ j, w j * x j ^ 2) * √(∑ j, w j * y j ^ 2) := by
    rw [← Real.sqrt_mul hX]
    apply Real.le_sqrt_of_sq_le
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => √(w j) * x j) (fun j => √(w j) * y j)
    have e1 : ∀ j, √(w j) * x j * (√(w j) * y j) = w j * x j * y j := fun j => by
      rw [show √(w j) * x j * (√(w j) * y j) = (√(w j) * √(w j)) * x j * y j by ring,
        Real.mul_self_sqrt (hw j)]
    have e2 : ∀ j, (√(w j) * x j) ^ 2 = w j * x j ^ 2 := fun j => by
      rw [mul_pow, Real.sq_sqrt (hw j)]
    have e3 : ∀ j, (√(w j) * y j) ^ 2 = w j * y j ^ 2 := fun j => by
      rw [mul_pow, Real.sq_sqrt (hw j)]
    simpa only [e1, e2, e3] using this
  calc ∑ j, w j * z j ^ 2 ≤ ∑ j, w j * (x j + y j) ^ 2 :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hz j) (hxyz j) 2) (hw j)
    _ = ∑ j, w j * x j ^ 2 + 2 * ∑ j, w j * x j * y j + ∑ j, w j * y j ^ 2 := by
        rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, w j * x j ^ 2 + 2 * (√(∑ j, w j * x j ^ 2) * √(∑ j, w j * y j ^ 2)) +
          ∑ j, w j * y j ^ 2 := by linarith
    _ = (√(∑ j, w j * x j ^ 2) + √(∑ j, w j * y j ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]; ring

/-! ### `e_V` as a squared norm of a linear image of `V` -/

set_option linter.unusedDecidableInType false in
lemma sqrt_herm (M : Matrix n n ℂ) : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

set_option linter.unusedDecidableInType false in
lemma sqrt_sq {M : Matrix n n ℂ} (hM : M.PosSemidef) : CFC.sqrt M * CFC.sqrt M = M :=
  CFC.sqrt_mul_sqrt_self M hM.nonneg

/-- The off-diagonal block `√M_a X √N_b`. -/
noncomputable def blk (M N : S → Matrix n n ℂ) (X : Matrix n n ℂ) (a b : S) : Matrix n n ℂ :=
  CFC.sqrt (M a) * X * CFC.sqrt (N b)

omit [DecidableEq S] in
lemma trace_blk {M N : S → Matrix n n ℂ} (hM : IsPOVM M) (hN : IsPOVM N) {X : Matrix n n ℂ}
    (hX : X.IsHermitian) (a b : S) :
    ((blk M N X a b)ᴴ * blk M N X a b).trace = (M a * X * N b * X).trace := by
  simp only [blk, conjTranspose_mul, sqrt_herm (M a), sqrt_herm (N b), hX.eq,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt (M a)) (CFC.sqrt (M a)), sqrt_sq (hM.1 a), trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [sqrt_sq (hN.1 b), trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **`d_X` as an off-diagonal norm.** For Hermitian `X`,
`d_X(M,N)² = ∑_{a ≠ b} ‖√M_a X √N_b‖²_HS`. -/
theorem dsq_eq_offDiag {M N : S → Matrix n n ℂ} (hM : IsPOVM M) (hN : IsPOVM N)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    dsq X M N = ∑ a, ∑ b, if a = b then 0 else ((blk M N X a b)ᴴ * blk M N X a b).trace.re := by
  have htot : (X * X).trace.re = ∑ a, ∑ b, (M a * X * N b * X).trace.re := by
    have : X * X = ∑ a, ∑ b, M a * X * N b * X := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hM.2, hN.2, Matrix.one_mul,
        Matrix.mul_one]
    rw [this, trace_sum, Complex.re_sum]
    exact sum_congr rfl fun a _ => by rw [trace_sum, Complex.re_sum]
  rw [dsq, htot, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.add_sum_erase _ _ (mem_univ a), ← Finset.add_sum_erase _ _ (mem_univ a)]
  simp only [ite_true, zero_add, add_sub_cancel_left]
  exact sum_congr rfl fun b hb => by
    have hne : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
    simp only [hne, ite_false]
    rw [trace_blk hM hN hX]

/-- The vector whose squared norm is `e_V(F)`. -/
noncomputable def eVec (q : T → ℝ) (A : T → S → Matrix n n ℂ) (ev : T → L → S)
    (F : L → Matrix n n ℂ) (X : Matrix n n ℂ) : EuclideanSpace ℂ ((T × S × S) × n × n) :=
  vecList fun j : T × S × S => ((√(q j.1) : ℝ) : ℂ) •
    (if j.2.1 = j.2.2 then 0 else blk (A j.1) (group ev F j.1) X j.2.1 j.2.2)

theorem eV_eq_norm (q : T → ℝ) (hq : ∀ t, 0 ≤ q t) {A : T → S → Matrix n n ℂ}
    (hA : ∀ t, IsPOVM (A t)) (ev : T → L → S) {F : L → Matrix n n ℂ} (hF : IsPOVM F)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    eV q A ev X F = ‖eVec q A ev F X‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, eVec, inner_vecList, map_sum, eV]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [dsq_eq_offDiag (hA t) (group_isPOVM ev hF t) hX, Finset.mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  split_ifs with h
  · simp
  · dsimp only
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul, trace_smul,
      smul_eq_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hq t), RCLike.re_to_complex,
      Complex.re_ofReal_mul]

omit [Fintype S] [Fintype T] in
lemma eVec_lin (q : T → ℝ) (A : T → S → Matrix n n ℂ) (ev : T → L → S) (F : L → Matrix n n ℂ)
    {I : Type*} [Fintype I] (c : I → ℝ) (V : I → Matrix n n ℂ) :
    eVec q A ev F (∑ i, (c i : ℂ) • V i) = ∑ i, (c i : ℂ) • eVec q A ev F (V i) := by
  ext x
  simp only [eVec, vecList, blk, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_eq_mul]
  split_ifs
  · simp
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring

/-- `‖∑ c_i v_i‖² ≤ (∑ c_i²)(∑ ‖v_i‖²)`. -/
lemma norm_sum_smul_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {I : Type*} [Fintype I] (c : I → ℝ) (v : I → E) :
    ‖∑ i, (c i : ℂ) • v i‖ ^ 2 ≤ (∑ i, c i ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i, (c i : ℂ) • v i‖ ≤ ∑ i, |c i| * ‖v i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => |c i|) (fun i => ‖v i‖)
  simp only [sq_abs] at h2
  calc ‖∑ i, (c i : ℂ) • v i‖ ^ 2 ≤ (∑ i, |c i| * ‖v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-! ### Lemma 5.2 -/

/-- **Lemma 5.2 (merging any finite number of predictors).** Let `V_i ⪰ 0` and let `G_i` be
complete word POVMs with errors `e_i = e_{V_i}(G_i)`. There is a single POVM `H` (the pretty good
measurement of `ω_P = ∑_i V_i G_{i,P} V_i`) with `∑_i e_{V_i}(H) ≤ (1+√2)² ∑_i e_i`, and, for all
`a_i ≥ 0`, `e_{∑ a_i V_i}(H) ≤ (∑ a_i²) (1+√2)² ∑_i e_i`. No distance assumption is needed. -/
theorem merge {I : Type*} [Fintype I] [Nonempty L] (q : T → ℝ) (hq : ∀ t, 0 ≤ q t)
    (ev : T → L → S) {A : T → S → Matrix n n ℂ} (hA : ∀ t, IsPOVM (A t))
    {V : I → Matrix n n ℂ} (hV : ∀ i, (V i).PosSemidef) {G : I → L → Matrix n n ℂ}
    (hG : ∀ i, IsPOVM (G i)) :
    ∃ H : L → Matrix n n ℂ, IsPOVM H ∧
      ∑ i, eV q A ev (V i) H ≤ (1 + √2) ^ 2 * ∑ i, eV q A ev (V i) (G i) ∧
      ∀ c : I → ℝ, eV q A ev (∑ i, (c i : ℂ) • V i) H ≤
        (∑ i, c i ^ 2) * ((1 + √2) ^ 2 * ∑ i, eV q A ev (V i) (G i)) := by
  set e := ∑ i, eV q A ev (V i) (G i)
  -- the ensemble and its pretty good measurement
  set σ : L → Matrix n n ℂ := fun P => ∑ i, V i * G i P * V i
  have hσ : ∀ P, (σ P).PosSemidef := fun P => posSemidef_sum _ fun i _ => by
    simpa only [(hV i).isHermitian.eq] using ((hG i).1 P).mul_mul_conjTranspose_same (V i)
  set c : L → ℝ := fun _ => 1 / (Fintype.card L : ℝ)
  have hc : ∀ P, 0 ≤ c P := fun _ => by positivity
  have hc1 : ∑ P, c P = 1 := by
    simp only [c, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  set H := pgm σ c
  have hHP : IsPOVM' H := pgm_isPOVM hσ hc hc1
  have hH : IsPOVM H := ⟨hHP.1, hHP.2⟩
  have hGsum : ∀ i, ∑ P, G i P = 1 := fun i => (hG i).2
  -- Lemma 3.2 on the ensemble
  have hpgm := (pgm_lemma hσ hc hc1 q hq ev A fun t => ⟨(hA t).1, (hA t).2⟩).1
  simp only [σ, ens_error ev V G hGsum] at hpgm
  -- `∑_t q_t ∑_i d(H[t], G_i[t])² ≤ 2e`
  have h2e : ∑ i, ∑ t, q t * dsq (V i) (group ev (G i) t) (group ev H t) ≤ 2 * e := by
    calc ∑ i, ∑ t, q t * dsq (V i) (group ev (G i) t) (group ev H t)
        = ∑ t, q t * ∑ i, dsq (V i) (group ev H t) (group ev (G i) t) := by
          rw [Finset.sum_comm]
          exact sum_congr rfl fun t _ => by rw [Finset.mul_sum]; simp only [dsq_comm]
      _ ≤ 2 * ∑ t, q t * ∑ i, dsq (V i) (A t) (group ev (G i) t) := hpgm
      _ = 2 * e := by
          congr 1
          simp only [e, eV, Finset.mul_sum]
          exact Finset.sum_comm
  -- the triangle inequality and Minkowski
  have hnn : ∀ i (M N : S → Matrix n n ℂ), IsPOVM M → IsPOVM N → 0 ≤ dsq (V i) M N :=
    fun i M N hM hN => dsq_nonneg (hV i) hM hN
  have hmain : ∑ i, eV q A ev (V i) H ≤ (1 + √2) ^ 2 * e := by
    have hmk := minkowski (J := I × T) (fun j => q j.2)
      (fun j => √(dsq (V j.1) (A j.2) (group ev (G j.1) j.2)))
      (fun j => √(dsq (V j.1) (group ev (G j.1) j.2) (group ev H j.2)))
      (fun j => √(dsq (V j.1) (A j.2) (group ev H j.2)))
      (fun j => hq j.2) (fun j => Real.sqrt_nonneg _)
      (fun j => gram_lemma_triangle (hV j.1) (hA j.2) (group_isPOVM ev (hG j.1) j.2)
        (group_isPOVM ev hH j.2))
    simp only [Real.sq_sqrt (hnn _ _ _ (hA _) (group_isPOVM ev hH _)),
      Real.sq_sqrt (hnn _ _ _ (hA _) (group_isPOVM ev (hG _) _)),
      Real.sq_sqrt (hnn _ _ _ (group_isPOVM ev (hG _) _) (group_isPOVM ev hH _)),
      Fintype.sum_prod_type] at hmk
    have he0 : 0 ≤ e := sum_nonneg fun i _ => sum_nonneg fun t _ =>
      mul_nonneg (hq t) (hnn _ _ _ (hA t) (group_isPOVM ev (hG i) t))
    calc ∑ i, eV q A ev (V i) H = ∑ i, ∑ t, q t * dsq (V i) (A t) (group ev H t) := rfl
      _ ≤ (√e + √(∑ i, ∑ t, q t * dsq (V i) (group ev (G i) t) (group ev H t))) ^ 2 := hmk
      _ ≤ (√e + √(2 * e)) ^ 2 := by gcongr
      _ = (1 + √2) ^ 2 * e := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have := Real.sq_sqrt he0
          nlinarith [this]
  refine ⟨H, hH, hmain, fun c' => ?_⟩
  -- the second assertion
  have hherm : (∑ i, (c' i : ℂ) • V i).IsHermitian := by
    simp only [IsHermitian, conjTranspose_sum, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, fun i => (hV i).isHermitian.eq]
  rw [eV_eq_norm q hq hA ev hH hherm, eVec_lin]
  refine (norm_sum_smul_sq_le c' _).trans ?_
  gcongr
  rw [← sum_congr rfl fun i _ => eV_eq_norm q hq hA ev hH (hV i).isHermitian]
  exact hmain

end Papers.LowTotalDegree.Merge
