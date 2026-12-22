module

public import Papers.LowTotalDegree.RevisedTensor.CheckedListPower
import Mathlib.Tactic

/-! The state-preserving checks for main.tex §3. The near-predictability threshold
is a parameter, so the manuscript's 7/8 factor does not use the older 3/4 bound. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N A Q I : Type*} [Fintype N] [Fintype A] [Fintype Q] [Fintype I]

set_option maxHeartbeats 650000 in
-- The comparison expands the two probe arguments over three finite indices.
/-- Coefficient contraction with the homogeneous no-prediction inequality.
Using a maximizing selector avoids dividing by any point probability. -/
theorem stateCheck_probe_contraction_at [DecidableEq N] [Nonempty A]
    (α : ℝ) (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ) (f : Q → A), (∑ x, p x * realForm (M x (f x)) u u) ≤
      α * realForm (1 : Matrix N N ℂ) u u)
    (W : I → Matrix N N ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hW : ListProbeBound (X * X) W b) :
    ∀ v w : N → ℂ, (∑ x, p x * ∑ a, ∑ i, Complex.normSq
      (star v ⬝ᵥ ((stateCheckFactor (fun c => CFC.sqrt (M x c)) X a * W i *
        (stateCheckFactor (fun c => CFC.sqrt (M x c)) X a)ᴴ) *ᵥ w))) ≤
      (α * b) * realForm (X * X) v v * realForm (X * X) w w := by
  classical
  intro v w
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let t (x : Q) (a : A) (u : N → ℂ) := realForm (M x a) (X *ᵥ u) (X *ᵥ u)
  let r (u : N → ℂ) := realForm (X * X) u u
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ (hM x a).nonneg
  have hstate (u : N → ℂ) : realForm (1 : Matrix N N ℂ) (X *ᵥ u) (X *ᵥ u) = r u := by
    have h := quadraticForm_sandwich X (1 : Matrix N N ℂ) u
    rw [hX.isHermitian.eq, Matrix.mul_one] at h
    exact h.symm
  have hts (x : Q) (u : N → ℂ) : (∑ a, t x a u) = r u := by
    simp only [t, realForm_sum, hM1, hstate]
  have htn (x : Q) (a : A) (u : N → ℂ) : 0 ≤ t x a u :=
    realForm_psd_nonneg (hM x a) _
  have hps : (X * X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  have hrn (u : N → ℂ) : 0 ≤ r u := realForm_psd_nonneg hps u
  have hl (x : Q) (a : A) (u : N → ℂ) :
      realForm (X * X) ((L x a)ᴴ *ᵥ u) ((L x a)ᴴ *ᵥ u) ≤ t x a u := by
    have hcap := stateCheckFactor_effect_cap (K x) (hK x) hX a
    rw [hsq] at hcap
    have h := realForm_cap hcap u
    have he := quadraticForm_sandwich X (M x a) u
    rw [hX.isHermitian.eq] at he
    change _ ≤ t x a u
    rw [quadraticForm_sandwich, he] at h
    exact h
  have hpoint (x : Q) (a : A) :
      (∑ i, Complex.normSq (star v ⬝ᵥ ((L x a * W i * (L x a)ᴴ) *ᵥ w))) ≤
        b * t x a v * t x a w := by
    simp only [matrixCoefficient_sandwich]
    exact (hW _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hl x a v) hb) (hl x a w)
      (realForm_psd_nonneg hps _) (mul_nonneg hb (htn x a v)))
  obtain ⟨f, hf⟩ : ∃ f : Q → A, ∀ x a, t x a v ≤ t x (f x) v := by
    have hh (x : Q) : ∃ a, ∀ c, t x c v ≤ t x a v := by
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image univ (fun c => t x c v) univ_nonempty
      exact ⟨a, fun c => ha c (mem_univ c)⟩
    choose f hf using hh
    exact ⟨f, hf⟩
  have hnp' : (∑ x, p x * t x (f x) v) ≤ α * r v := by
    simpa only [t, hstate] using hnp (X *ᵥ v) f
  calc
    _ ≤ ∑ x, p x * ∑ a, b * t x a v * t x a w :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hpoint x a) (hp x)
    _ ≤ ∑ x, p x * ∑ a, b * t x (f x) v * t x a w :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hf x a) hb) (htn x a w)) (hp x)
    _ = (∑ x, p x * t x (f x) v) * (b * r w) := by
      simp only [← Finset.mul_sum, hts, Finset.sum_mul]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hnp' (mul_nonneg hb (hrn w))).trans_eq (by
      change α * r v * (b * r w) = (α * b) * r v * r w
      ring)

omit [Fintype A] in
/-- Normalization of nonzero vectors converts the unit-vector prediction
hypothesis to a homogeneous inequality. Zero vectors impose no restriction. -/
theorem homogeneous_no_prediction_at [DecidableEq N]
    (α : ℝ) (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ α) :
    ∀ (u : N → ℂ) (f : Q → A), (∑ x, p x * realForm (M x (f x)) u u) ≤
      α * realForm (1 : Matrix N N ℂ) u u := by
  intro u f
  by_cases hu : u = 0
  · subst u
    norm_num [realForm]
  let a := realForm (1 : Matrix N N ℂ) u u
  have ha : 0 < a := by
    unfold a realForm
    exact (Complex.pos_iff.mp (Matrix.PosDef.one.dotProduct_mulVec_pos hu)).1
  let c : ℝ := (√a)⁻¹
  have hc : 0 < c ^ 2 := by
    have := Real.sqrt_pos.mpr ha
    dsimp [c]
    positivity
  have he : c ^ 2 * a = 1 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  have h := hnp ((c : ℂ) • u) (by rw [realForm_real_smul]; exact he) f
  simp only [realForm_real_smul] at h
  have h' : c ^ 2 * (∑ x, p x * realForm (M x (f x)) u u) ≤ c ^ 2 * (α * a) := by
    rw [show c ^ 2 * (α * a) = α by linear_combination (α) * he]
    rw [Finset.mul_sum]
    convert h using 1
    exact sum_congr rfl fun x _ => by ring
  exact le_of_mul_le_mul_left h' hc

theorem weighted_stateCheck_probe_at [DecidableEq N] [Nonempty A]
    (α : ℝ) (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ α)
    (W : I → Matrix N N ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hW : ListProbeBound (X * X) W b) :
    ListProbeBound (X * X) (weightedCheckedList p
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X) W) (α * b) := by
  intro v w
  simpa only [Fintype.sum_prod_type, weightedCheckedList, check_smul_probe _ (hp _),
    mul_sum] using stateCheck_probe_contraction_at α p hp M hM hM1 hX
      (homogeneous_no_prediction_at α p M hnp) W hb hW v w

variable [DecidableEq N]

theorem checkedListPower_probe_at [Nonempty A]
    (α : ℝ) (hα : 0 ≤ α) (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ α)
    (W : I → Matrix N N ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hW : ListProbeBound (X * X) W b) (k : ℕ) :
    ListProbeBound (X * X) (checkedListPower p
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X) W k) ((α) ^ k * b) := by
  induction k with
  | zero =>
    intro v w
    have he : (∑ j : CheckPath Q A I 0, Complex.normSq (star v ⬝ᵥ (W j.down *ᵥ w))) =
        ∑ i, Complex.normSq (star v ⬝ᵥ (W i *ᵥ w)) :=
      Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
    simpa only [checkedListPower, he, pow_zero, one_mul] using hW v w
  | succ k ih =>
    have he : α ^ (k + 1) * b = (α) * ((α) ^ k * b) := by
      rw [pow_succ', mul_assoc]
    rw [he]
    exact weighted_stateCheck_probe_at α p hp M hM hM1 hX hnp _ (by positivity) ih

end Papers.LowTotalDegree.BCSHalting
