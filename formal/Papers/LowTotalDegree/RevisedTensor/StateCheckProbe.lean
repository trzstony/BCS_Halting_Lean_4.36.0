module

public import Papers.LowTotalDegree.RevisedTensor.StateCheckIteration
import Mathlib.Tactic

/-! Matrix coefficient contraction for the state-preserving checks (M2, M5). -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N A Q I : Type*} [Fintype N] [Fintype A] [Fintype Q] [Fintype I]

/-- State-weighted bound on every pair of matrix-coefficient probes of a list. -/
def ListProbeBound (ρ : Matrix N N ℂ) (W : I → Matrix N N ℂ) (b : ℝ) : Prop :=
  ∀ v w : N → ℂ,
    (∑ i, Complex.normSq (star v ⬝ᵥ (W i *ᵥ w))) ≤
      b * realForm ρ v v * realForm ρ w w

theorem matrixCoefficient_sandwich (L W : Matrix N N ℂ) (v w : N → ℂ) :
    star v ⬝ᵥ ((L * W * Lᴴ) *ᵥ w) =
      star (Lᴴ *ᵥ v) ⬝ᵥ (W *ᵥ (Lᴴ *ᵥ w)) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

theorem quadraticForm_sandwich (L W : Matrix N N ℂ) (v : N → ℂ) :
    realForm (L * W * Lᴴ) v v = realForm W (Lᴴ *ᵥ v) (Lᴴ *ᵥ v) :=
  congrArg Complex.re (matrixCoefficient_sandwich L W v v)

theorem realForm_sub_right (M K : Matrix N N ℂ) (v : N → ℂ) :
    realForm (M - K) v v = realForm M v v - realForm K v v := by
  simp only [realForm, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem realForm_psd_nonneg {M : Matrix N N ℂ} (hM : M.PosSemidef) (v : N → ℂ) :
    0 ≤ realForm M v v := by
  simpa only [realForm, RCLike.re_to_complex] using hM.re_dotProduct_nonneg v

theorem realForm_cap {M K : Matrix N N ℂ} (h : (M - K).PosSemidef) (v : N → ℂ) :
    realForm K v v ≤ realForm M v v := by
  have hh := realForm_psd_nonneg h v
  rw [realForm_sub_right] at hh
  exact sub_nonneg.mp hh

theorem realForm_sum (M : A → Matrix N N ℂ) (v : N → ℂ) :
    (∑ a, realForm (M a) v v) = realForm (∑ a, M a) v v := by
  simp only [realForm, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]


set_option maxHeartbeats 650000 in
-- The comparison expands the two probe arguments over three finite indices.
/-- Coefficient contraction with the homogeneous no-prediction inequality.
Using a maximizing selector avoids dividing by any point probability. -/
theorem stateCheck_probe_contraction [DecidableEq N] [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ) (f : Q → A), (∑ x, p x * realForm (M x (f x)) u u) ≤
      (3 / 4 : ℝ) * realForm (1 : Matrix N N ℂ) u u)
    (W : I → Matrix N N ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hW : ListProbeBound (X * X) W b) :
    ∀ v w : N → ℂ, (∑ x, p x * ∑ a, ∑ i, Complex.normSq
      (star v ⬝ᵥ ((stateCheckFactor (fun c => CFC.sqrt (M x c)) X a * W i *
        (stateCheckFactor (fun c => CFC.sqrt (M x c)) X a)ᴴ) *ᵥ w))) ≤
      (3 / 4 * b) * realForm (X * X) v v * realForm (X * X) w w := by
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
  have hnp' : (∑ x, p x * t x (f x) v) ≤ (3 / 4 : ℝ) * r v := by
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
      change (3 / 4 : ℝ) * r v * (b * r w) = (3 / 4 * b) * r v * r w
      ring)


theorem realForm_real_smul (M : Matrix N N ℂ) (c : ℝ) (u : N → ℂ) :
    realForm M ((c : ℂ) • u) ((c : ℂ) • u) = c ^ 2 * realForm M u u := by
  unfold realForm
  have hc : star ((c : ℂ) • u) = (c : ℂ) • star u := by
    ext i
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    exact mul_comm _ _
  rw [hc, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

omit [Fintype A] in
/-- Normalization of nonzero vectors converts the unit-vector prediction
hypothesis to a homogeneous inequality. Zero vectors impose no restriction. -/
theorem homogeneous_no_prediction [DecidableEq N]
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ 3 / 4) :
    ∀ (u : N → ℂ) (f : Q → A), (∑ x, p x * realForm (M x (f x)) u u) ≤
      (3 / 4 : ℝ) * realForm (1 : Matrix N N ℂ) u u := by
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
  have h' : c ^ 2 * (∑ x, p x * realForm (M x (f x)) u u) ≤ c ^ 2 * (3 / 4 * a) := by
    rw [show c ^ 2 * (3 / 4 * a) = 3 / 4 by linear_combination (3 / 4) * he]
    rw [Finset.mul_sum]
    convert h using 1
    exact sum_congr rfl fun x _ => by ring
  exact le_of_mul_le_mul_left h' hc

end Papers.LowTotalDegree.RevisedTensor
