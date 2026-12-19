module

public import Papers.LowTotalDegree.RevisedTensor.PowerMarginal
import Mathlib.Tactic

/-! Replace a tuple-valued forecast by separate tables on an arbitrary conditional state. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N Q A : Type*} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A] [Nonempty A]

/-- Unnormalized probability of a product measurement outcome. -/
noncomputable def weightedOutcome (M : Q → A → Matrix N N ℂ) (n : ℕ)
    (Ω : Matrix (PowerIndex N n) (PowerIndex N n) ℂ)
    (x : PowerIndex Q n) (a : PowerIndex A n) : ℝ :=
  (effectPower M n x a * Ω).trace.re

omit [DecidableEq A] [Nonempty A] in
theorem weightedOutcome_nonneg
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x)) (n : ℕ)
    (Ω : Matrix (PowerIndex N n) (PowerIndex N n) ℂ) (hΩ : Ω.PosSemidef)
    (x : PowerIndex Q n) (a : PowerIndex A n) : 0 ≤ weightedOutcome M n Ω x a :=
  Comparison.re_trace_mul_nonneg (effectPower_povm M hM n x |>.1 a) hΩ

omit [DecidableEq A] [Nonempty A] in
theorem weightedOutcome_sum
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x)) (n : ℕ)
    (Ω : Matrix (PowerIndex N n) (PowerIndex N n) ℂ) (x : PowerIndex Q n) :
    ∑ a, weightedOutcome M n Ω x a = Ω.trace.re := by
  simp only [weightedOutcome, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    (effectPower_povm M hM n x).2, Matrix.one_mul]

omit [Nonempty A] in
theorem weightedOutcome_coordinate
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x)) (n : ℕ)
    (Ω : Matrix (PowerIndex N n) (PowerIndex N n) ℂ)
    (x : PowerIndex Q n) (i : Fin n) (a : A) :
    (∑ b ∈ univ.filter (fun b : PowerIndex A n => powerIndexEquiv A n b i = a),
      weightedOutcome M n Ω x b) =
      (coordinateEffect M n i (powerIndexEquiv Q n x i) a * Ω).trace.re := by
  simp only [weightedOutcome, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    effectPower_coordinate M hM n x i a]

omit [DecidableEq A] [Fintype A] in
theorem best_coordinate_tables [Finite A]
    (M : Q → A → Matrix N N ℂ) (n : ℕ)
    (Ω : Matrix (PowerIndex N n) (PowerIndex N n) ℂ) :
    ∃ g : Fin n → Q → A, ∀ i x a,
      (coordinateEffect M n i x a * Ω).trace.re ≤
        (coordinateEffect M n i x (g i x) * Ω).trace.re := by
  classical
  let _ := Fintype.ofFinite A
  have h (i : Fin n) (x : Q) : ∃ b : A, ∀ a,
      (coordinateEffect M n i x a * Ω).trace.re ≤ (coordinateEffect M n i x b * Ω).trace.re := by
    obtain ⟨b, _, hb⟩ := Finset.exists_max_image (univ : Finset A)
      (fun a => (coordinateEffect M n i x a * Ω).trace.re) Finset.univ_nonempty
    exact ⟨b, fun a => hb a (mem_univ a)⟩
  choose g hg using h
  exact ⟨g, hg⟩

omit [Nonempty A] in
theorem scaled_marginal_mode_error {I : Type*} [Fintype I] [DecidableEq I]
    (p : (I → A) → ℝ) (hp : ∀ a, 0 ≤ p a) (mass : ℝ) (h : ∑ a, p a = mass)
    (reported modes : I → A)
    (hmode : ∀ i a,
      (∑ u ∈ univ.filter (fun u : I → A => u i = a), p u) ≤
      ∑ u ∈ univ.filter (fun u : I → A => u i = modes i), p u) :
    mass - p modes ≤ 2 * (mass - p reported) := by
  have hm : 0 ≤ mass := h ▸ sum_nonneg fun a _ => hp a
  rcases hm.eq_or_lt with he | he
  · have hz (a : I → A) : p a = 0 := by
      have hl := single_le_sum (fun b _ => hp b) (mem_univ a)
      rw [h, ← he] at hl
      exact le_antisymm hl (hp a)
    rw [hz, hz, ← he]
    norm_num
  · let q (x : I → A) := p x / mass
    have hq : ∑ a, q a = 1 := by rw [show ∑ a, q a = (∑ a, p a) / mass from (sum_div _ _ _).symm,
      h, div_self he.ne']
    have hqmode (i : I) (a : A) :
        (∑ u ∈ univ.filter (fun u : I → A => u i = a), q u) ≤
          ∑ u ∈ univ.filter (fun u : I → A => u i = modes i), q u := by
      simp only [q, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hmode i a) he.le
    have hh := marginal_modes_error q (fun a => div_nonneg (hp a) he.le) hq
      reported modes hqmode
    have hs := mul_le_mul_of_nonneg_left hh he.le
    have heq (x : I → A) : mass * (1 - q x) = mass - p x := by
      simp only [q, mul_sub, mul_one]
      field_simp
    rw [mul_left_comm mass 2, heq, heq] at hs
    exact hs


omit [DecidableEq A] in
/-- The same separate tables work across all queries for this conditional state. -/
theorem separate_modes_for_state
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x)) (n : ℕ)
    (Ω : Matrix (PowerIndex N n) (PowerIndex N n) ℂ) (hΩ : Ω.PosSemidef) :
    ∃ g : Fin n → Q → A, ∀ x (b : PowerIndex A n),
      Ω.trace.re - weightedOutcome M n Ω x
        ((powerIndexEquiv A n).symm (fun i => g i (powerIndexEquiv Q n x i))) ≤
      2 * (Ω.trace.re - weightedOutcome M n Ω x b) := by
  classical
  obtain ⟨g, hg⟩ := best_coordinate_tables M n Ω
  refine ⟨g, fun x b => ?_⟩
  let e := powerIndexEquiv A n
  let p (a : Fin n → A) := weightedOutcome M n Ω x (e.symm a)
  have htotal : ∑ a, p a = Ω.trace.re := by
    rw [← weightedOutcome_sum M hM n Ω x]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hMarg (i : Fin n) (a : A) :
      (∑ u ∈ univ.filter (fun u : Fin n → A => u i = a), p u) =
        (coordinateEffect M n i (powerIndexEquiv Q n x i) a * Ω).trace.re := by
    rw [← weightedOutcome_coordinate M hM n Ω x i a, Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv e.symm _ _ fun u => ?_
    simp only [show powerIndexEquiv A n = e from rfl, Equiv.apply_symm_apply, p]
  simpa only [p, e, Equiv.symm_apply_apply] using
    scaled_marginal_mode_error p (fun a => weightedOutcome_nonneg M hM n Ω hΩ x (e.symm a))
      Ω.trace.re htotal (e b) (fun i => g i (powerIndexEquiv Q n x i))
      (by intro i a; rw [hMarg, hMarg]; exact hg i _ a)

end Papers.LowTotalDegree.RevisedTensor
