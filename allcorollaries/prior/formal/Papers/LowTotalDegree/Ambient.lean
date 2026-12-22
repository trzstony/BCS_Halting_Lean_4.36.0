module

public import Papers.LowTotalDegree.Cut
import Mathlib.Tactic

/-!
# Ambient list estimates (`label-free-final`, Sections 4–5)

Source: revised `label-free-final.tex`, Section 4, `(eq:prod)`, `(eq:commute)`, `(eq:energy)`
and Section 5, "Restoring both marginals".

Lists `W = (W_a)` of `D × D` matrices carry the energy
`𝓔(W) = ¼ E_i ∑_a ‖[B_i, W_a]‖₂²`.

## Main results

* `hs_sum_mul_le` — `‖∑_a X_a Y_a‖² ≤ ∑_a ‖X_a‖²` when `∑_a Y_a^* Y_a ⪯ I`.
* `Setup.sqrt_energy_prod_le` — **`(eq:prod)`**: `√𝓔(KW) ≤ √𝓔(K) + √𝓔(W)` for admissible lists.
* `Setup.energy_gram_le` — `𝓔(∑_a W_a W_a^*) ≤ 4 𝓔(W)`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

section General

variable {j k l : Type*} [Fintype j] [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

/-- `‖X Y‖² ≤ ‖X‖²` when `Y Y^* ⪯ I` (rectangular). -/
lemma hs_mul_right_le' {Y : Matrix k l ℂ} (hY : (1 - Y * Yᴴ).PosSemidef) (X : Matrix j k ℂ) :
    hs (X * Y) ≤ hs X := by
  have e1 : hs (X * Y) = (Y * Yᴴ * (Xᴴ * X)).trace.re := by
    rw [hs_eq_trace_re']
    congr 1
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have e2 : hs X = (1 * (Xᴴ * X)).trace.re := by rw [Matrix.one_mul, hs_eq_trace_re]
  rw [e1, e2]
  exact re_trace_mul_mono' (posSemidef_conjTranspose_mul_self X) hY

/-- `C^* C ⪯ I` implies `C C^* ⪯ I`. -/
lemma contr_adj {C : Matrix k l ℂ} (hC : (1 - Cᴴ * C).PosSemidef) : (1 - C * Cᴴ).PosSemidef := by
  have herm : (1 - C * Cᴴ).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  refine psd_of_re_nonneg herm fun z => ?_
  set w := Cᴴ *ᵥ z
  have hw : (star z ⬝ᵥ ((C * Cᴴ) *ᵥ z)).re = nsq w := by
    have := nsq_mulVec' Cᴴ z
    rw [conjTranspose_conjTranspose] at this
    rw [← this, Complex.ofReal_re]
  have hz : (star z ⬝ᵥ z).re = nsq z := by
    have := nsq_eq z; rw [ip] at this; rw [← this, Complex.ofReal_re]
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, hw, hz]
  -- `‖w‖² = ⟨z, C w⟩ ≤ ‖z‖ ‖C w‖ ≤ ‖z‖ ‖w‖`
  have h1 : (nsq w : ℂ) = ip z (C *ᵥ w) := by
    rw [nsq_eq, ip, ip]
    simp only [w, star_mulVec, conjTranspose_conjTranspose]
    rw [← dotProduct_mulVec]
  have h2 : nsq (C *ᵥ w) ≤ nsq w := by
    have h3 := re_qf_nonneg hC w
    rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at h3
    have h4 := congrArg Complex.re (nsq_mulVec' C w)
    have h5 := congrArg Complex.re (nsq_eq w)
    rw [Complex.ofReal_re] at h4 h5
    rw [ip] at h5
    linarith
  have h3 := normSq_ip_le z (C *ᵥ w)
  rw [← h1, Complex.normSq_ofReal] at h3
  have hw0 := nsq_nonneg w
  have hz0 := nsq_nonneg z
  nlinarith [mul_le_mul_of_nonneg_left h2 hz0]

/-- **Block Cauchy–Schwarz**: `‖∑_a X_a Y_a‖² ≤ ∑_a ‖X_a‖²` when `∑_a Y_a^* Y_a ⪯ I`. -/
lemma hs_sum_mul_le {κ : Type*} [Fintype κ] [DecidableEq κ] {Y : κ → Matrix k l ℂ}
    (hY : (1 - ∑ a, (Y a)ᴴ * Y a).PosSemidef) (X : κ → Matrix j k ℂ) :
    hs (∑ a, X a * Y a) ≤ ∑ a, hs (X a) := by
  set R : Matrix j (κ × k) ℂ := Matrix.of fun x p => X p.1 x p.2
  set C : Matrix (κ × k) l ℂ := Matrix.of fun p y => Y p.1 p.2 y
  have hRC : R * C = ∑ a, X a * Y a := by
    ext x y
    simp [R, C, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hCC : Cᴴ * C = ∑ a, (Y a)ᴴ * Y a := by
    ext x y
    simp [C, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, conjTranspose_apply]
  have hR : hs R = ∑ a, hs (X a) := by
    simp only [hs, R, of_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [← hRC, ← hR]
  exact hs_mul_right_le' (contr_adj (by rwa [hCC])) R

/-- **Jensen for matrices**: `‖∑ w_j X_j‖² ≤ ∑ w_j ‖X_j‖²`. -/
lemma hs_wsum_le {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (X : κ → Matrix j k ℂ) : hs (∑ x, (w x : ℂ) • X x) ≤ ∑ x, w x * hs (X x) := by
  unfold hs
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∑ a, ∑ b, Complex.normSq (∑ x, (w x : ℂ) * X x a b)
      ≤ ∑ a, ∑ b, ∑ x, w x * Complex.normSq (X x a b) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => normSq_wsum_le w hw hw1 _
    _ = ∑ x, w x * ∑ a, ∑ b, Complex.normSq (X x a b) := by
        simp only [Finset.mul_sum]
        rw [eq_comm, Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm

/-- `‖c X‖² = |c|² ‖X‖²` for real `c`. -/
lemma hs_real_smul (c : ℝ) (X : Matrix j k ℂ) : hs ((c : ℂ) • X) = c ^ 2 * hs X := by
  rw [hs_smul, Complex.normSq_ofReal, sq]

/-- The weighted triangle inequality for squared norms of lists. -/
lemma sqrt_wsum_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : ι → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (P Q : ι → κ → Matrix j k ℂ) :
    √(∑ i, ν i * ∑ x, hs (P i x + Q i x)) ≤
      √(∑ i, ν i * ∑ x, hs (P i x)) + √(∑ i, ν i * ∑ x, hs (Q i x)) := by
  have e : ∀ R : ι → κ → Matrix j k ℂ, ∑ i, ν i * ∑ x, hs (R i x) =
      lhs (fun p : ι × κ => ((√(ν p.1) : ℝ) : ℂ) • R p.1 p.2) := fun R => by
    simp only [lhs, hs_real_smul, Real.sq_sqrt (hν _), Fintype.sum_prod_type, Finset.mul_sum]
  rw [e, e, e]
  have := sqrt_lhs_add_le (fun p : ι × κ => ((√(ν p.1) : ℝ) : ℂ) • P p.1 p.2)
    (fun p : ι × κ => ((√(ν p.1) : ℝ) : ℂ) • Q p.1 p.2)
  have e2 : (fun p : ι × κ => ((√(ν p.1) : ℝ) : ℂ) • (P p.1 p.2 + Q p.1 p.2)) =
      (fun p : ι × κ => ((√(ν p.1) : ℝ) : ℂ) • P p.1 p.2) +
        (fun p : ι × κ => ((√(ν p.1) : ℝ) : ℂ) • Q p.1 p.2) := by
    funext p; simp only [Pi.add_apply, smul_add]
  rw [e2]
  exact this

end General

namespace Setup

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] (S : Setup d ι)

/-- The commutator `[B_i, X]`. -/
def cm (i : ι) (X : Matrix d d ℂ) : Matrix d d ℂ := S.B i * X - X * S.B i

lemma energy_eq_cm {κ : Type*} [Fintype κ] (W : κ → Matrix d d ℂ) :
    S.energy W = 1 / 4 * ((∑ i, S.ν i * ∑ a, hs (S.cm i (W a))) / Fintype.card d) := by
  simp only [energy, lhs, cm]
  congr 1
  rw [Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [mul_div_assoc]

lemma cm_mul (i : ι) (X Y : Matrix d d ℂ) : S.cm i (X * Y) = S.cm i X * Y + X * S.cm i Y := by
  simp only [cm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

lemma sqrt_energy_le_of {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ'']
    (W : κ → Matrix d d ℂ) (K : κ' → Matrix d d ℂ) (Q' : κ'' → Matrix d d ℂ)
    (P Q : ι → κ → Matrix d d ℂ)
    (hPQ : ∀ i a, S.cm i (W a) = P i a + Q i a)
    (hP : ∀ i, ∑ a, hs (P i a) ≤ ∑ a, hs (S.cm i (K a)))
    (hQ : ∀ i, ∑ a, hs (Q i a) ≤ ∑ a, hs (S.cm i (Q' a))) :
    √(S.energy W) ≤ √(S.energy K) + √(S.energy Q') := by
  have hD : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  simp only [energy_eq_cm]
  have h1 := sqrt_wsum_add_le S.ν S.ν_nonneg P Q
  simp only [← hPQ] at h1
  have h2 : √(∑ i, S.ν i * ∑ a, hs (P i a)) ≤ √(∑ i, S.ν i * ∑ a, hs (S.cm i (K a))) :=
    Real.sqrt_le_sqrt (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hP i) (S.ν_nonneg i))
  have h3 : √(∑ i, S.ν i * ∑ a, hs (Q i a)) ≤ √(∑ i, S.ν i * ∑ a, hs (S.cm i (Q' a))) :=
    Real.sqrt_le_sqrt (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hQ i) (S.ν_nonneg i))
  have e : ∀ x : ℝ, √(1 / 4 * (x / Fintype.card d)) = √(1 / 4 / Fintype.card d) * √x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    · push Not at hx
      rw [Real.sqrt_eq_zero'.mpr (by
          have : x / Fintype.card d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.le hD
          linarith), Real.sqrt_eq_zero'.mpr hx.le, mul_zero]
  rw [e, e, e, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((h1.trans (add_le_add h2 h3))) (Real.sqrt_nonneg _)

/-- **`(eq:prod)`**: `√𝓔(KW) ≤ √𝓔(K) + √𝓔(W)` for admissible lists. -/
theorem sqrt_energy_prod_le {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] {K : κ' → Matrix d d ℂ} {W : κ → Matrix d d ℂ} (hK : Adm K) (hW : Adm W) :
    √(S.energy (fun p : κ' × κ => K p.1 * W p.2)) ≤ √(S.energy K) + √(S.energy W) := by
  refine S.sqrt_energy_le_of _ K W (fun i p => S.cm i (K p.1) * W p.2)
    (fun i p => K p.1 * S.cm i (W p.2)) (fun i p => S.cm_mul i _ _) (fun i => ?_) (fun i => ?_)
  · rw [Fintype.sum_prod_type]
    exact sum_le_sum fun l _ => sum_hs_mul_left_le (W := W) hW.2 (S.cm i (K l))
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact sum_le_sum fun a _ => sum_hs_mul_right_le (W := K) hK.1 (S.cm i (W a))

/-- The triangle inequality for single matrices. -/
lemma sqrt_energy_add_le (X Y : Matrix d d ℂ) :
    √(S.energy (fun _ : Unit => X + Y)) ≤
      √(S.energy (fun _ : Unit => X)) + √(S.energy (fun _ : Unit => Y)) :=
  S.sqrt_energy_le_of _ (fun _ : Unit => X) (fun _ : Unit => Y) (fun i _ => S.cm i X)
    (fun i _ => S.cm i Y)
    (fun i _ => by simp only [cm, Matrix.mul_add, Matrix.add_mul]; abel)
    (fun i => le_rfl) (fun i => le_rfl)

lemma sqrt_energy_sub_le (X Y : Matrix d d ℂ) :
    √(S.energy (fun _ : Unit => X - Y)) ≤
      √(S.energy (fun _ : Unit => X)) + √(S.energy (fun _ : Unit => Y)) :=
  S.sqrt_energy_le_of _ (fun _ : Unit => X) (fun _ : Unit => Y) (fun i _ => S.cm i X)
    (fun i _ => -S.cm i Y)
    (fun i _ => by simp only [cm, Matrix.mul_sub, Matrix.sub_mul]; abel)
    (fun i => le_rfl) (fun i => by simp only [hs_neg]; exact le_rfl)

/-- `𝓔(∑_a W_a W_a^*) ≤ 4 𝓔(W)` for admissible `W`. -/
theorem energy_gram_le {κ : Type*} [Fintype κ] [DecidableEq κ] {W : κ → Matrix d d ℂ}
    (hW : Adm W) : S.energy (fun _ : Unit => ∑ a, W a * (W a)ᴴ) ≤ 4 * S.energy W := by
  simp only [energy_eq_cm, Finset.univ_unique, Finset.sum_singleton]
  have hD : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  have key : ∀ i, hs (S.cm i (∑ a, W a * (W a)ᴴ)) ≤ 4 * ∑ a, hs (S.cm i (W a)) := fun i => by
    set X := ∑ a, S.cm i (W a) * (W a)ᴴ
    have e : S.cm i (∑ a, W a * (W a)ᴴ) = X + -Xᴴ := by
      simp only [X, cm, conjTranspose_sum, conjTranspose_mul, conjTranspose_sub,
        conjTranspose_conjTranspose, S.Bstar, Matrix.mul_sum, Matrix.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        Matrix.sub_mul, Matrix.mul_assoc]
      refine sum_congr rfl fun a _ => ?_
      abel
    have hY : (1 - ∑ a, ((W a)ᴴ)ᴴ * (W a)ᴴ).PosSemidef := by
      simpa only [conjTranspose_conjTranspose] using hW.2
    have h1 := hs_sum_mul_le hY (fun a => S.cm i (W a))
    have h2 := hs_add_le X (-Xᴴ)
    rw [hs_neg, hs_conjTranspose] at h2
    rw [e]
    linarith
  have : ∑ i, S.ν i * hs (S.cm i (∑ a, W a * (W a)ᴴ)) ≤
      4 * ∑ i, S.ν i * ∑ a, hs (S.cm i (W a)) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (key i) (S.ν_nonneg i); linarith
  have h4 := div_le_div_of_nonneg_right this hD
  rw [mul_div_assoc] at h4
  linarith

end Setup

end Papers.LowTotalDegree.Joint
