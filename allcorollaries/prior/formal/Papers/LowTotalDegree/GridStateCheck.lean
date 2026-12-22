module

public import Papers.LowTotalDegree.RevisedTensor.StateCheckIteration
public import Papers.LowTotalDegree.RevisedTensor.StateCheckProbe
import Mathlib.Tactic

/-! State-check lemmas at the grid appendix's exact threshold s=2⁻¹² and
coefficient contraction 7/8. The proof is adapted from StateCheckCost,
StateCheckIteration, and StateCheckProbe without invoking their other constants. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder BigOperators

variable {N A Q I : Type*} [Fintype N] [Fintype A] [Fintype Q] [Fintype I]

omit [Fintype I] in
theorem grid_stateCheck_small_change [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).PosSemidef)
    (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8) :
    √(∑ x, p x * ∑ a, rectSquare
        ((stateCheckFactor (fun a => CFC.sqrt (M x a)) X a - CFC.sqrt (M x a)) * X)) ≤
      2 * (1 / 4096 : ℝ) ^ 2 := by
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by
    simpa only [K, CFC.sqrt_mul_sqrt_self _ (hM x _).nonneg] using hM1 x
  have hc := block_sqrt_commutator_budget p hp1 hp M hM hM1 hX.isHermitian
  let c := ∑ x, p x * ∑ a, rectSquare (K x a * X - X * K x a)
  have hc' : c ≤ 2 * (1 / 4096 : ℝ) ^ 8 :=
    (show c ≤ 2 * blockDefect p M X from hc).trans (by linarith)
  have hcr : √c ≤ (3 / 2 : ℝ) * (1 / 4096 : ℝ) ^ 4 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
    exact hc'.trans (by norm_num)
  have henv := checkEnvelope_weighted_cost p hp hp1 K hK hK1 hX.isHermitian ht
  have henv' : √(∑ x, p x * (checkEnvelope (K x) (X * X) - X * X).trace.re) ≤
      (7 / 4 : ℝ) * (1 / 4096 : ℝ) ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · change _ ≤ 2 * √c at henv
      calc
        _ ≤ 2 * √c := henv
        _ ≤ 2 * ((3 / 2 : ℝ) * (1 / 4096 : ℝ) ^ 4) := by linarith
        _ ≤ _ := by norm_num
  exact (stateCheck_factor_change p hp K hK hX).trans
    ((add_le_add henv' hcr).trans (by norm_num))


omit [Fintype N] [Fintype A] [Fintype Q] [Fintype I] in
theorem grid_stateCheck_defect_recurrence {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hs : √t ≤ √(d / 2) + 14 * (1 / 4096 : ℝ) ^ 4 + 4 * (1 / 4096 : ℝ) ^ 2) :
    t ≤ 3 / 4 * d + 75 * (1 / 4096 : ℝ) ^ 4 := by
  have hs' : √t ≤ √(d / 2) + 5 * (1 / 4096 : ℝ) ^ 2 := by
    refine hs.trans ?_
    linarith
  have hsq : t ≤ (√(d / 2) + 5 * (1 / 4096 : ℝ) ^ 2) ^ 2 := by
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t, Real.sqrt_nonneg (d / 2)]
  nlinarith [Real.sq_sqrt (show 0 ≤ d / 2 by positivity),
    sq_nonneg (√(d / 2) - 10 * (1 / 4096 : ℝ) ^ 2)]


set_option maxHeartbeats 600000 in
-- The coefficient comparison expands across three finite index sets.
theorem grid_stateCheck_probe_contraction [DecidableEq N] [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ) (f : Q → A), (∑ x, p x * realForm (M x (f x)) u u) ≤
      (7 / 8 : ℝ) * realForm (1 : Matrix N N ℂ) u u)
    (W : I → Matrix N N ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hW : ListProbeBound (X * X) W b) :
    ∀ v w : N → ℂ, (∑ x, p x * ∑ a, ∑ i, Complex.normSq
      (star v ⬝ᵥ ((stateCheckFactor (fun c => CFC.sqrt (M x c)) X a * W i *
        (stateCheckFactor (fun c => CFC.sqrt (M x c)) X a)ᴴ) *ᵥ w))) ≤
      (7 / 8 * b) * realForm (X * X) v v * realForm (X * X) w w := by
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
  have hnp' : (∑ x, p x * t x (f x) v) ≤ (7 / 8 : ℝ) * r v := by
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
      change (7 / 8 : ℝ) * r v * (b * r w) = (7 / 8 * b) * r v * r w
      ring)



omit [Fintype I] [Fintype A] in
theorem grid_homogeneous_no_prediction [DecidableEq N]
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ 7 / 8) :
    ∀ (u : N → ℂ) (f : Q → A), (∑ x, p x * realForm (M x (f x)) u u) ≤
      (7 / 8 : ℝ) * realForm (1 : Matrix N N ℂ) u u := by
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
  have h' : c ^ 2 * (∑ x, p x * realForm (M x (f x)) u u) ≤ c ^ 2 * (7 / 8 * a) := by
    rw [show c ^ 2 * (7 / 8 * a) = 7 / 8 by linear_combination (7 / 8) * he]
    rw [Finset.mul_sum]
    convert h using 1
    exact sum_congr rfl fun x _ => by ring
  exact le_of_mul_le_mul_left h' hc


omit [Fintype N] [Fintype A] [Fintype Q] [Fintype I] in
/-- Numerical mass part of (M6), from the complete-list loss and the norm
upper bound for the blocks discarded by the equality check. -/
theorem grid_stateCheck_mass_recurrence {d m r l : ℝ} (hd : 0 ≤ d)
    (hl : l ≤ 4 * √(2 : ℝ) * (1 / 4096 : ℝ) ^ 4)
    (hr : r ≥ m - l - (√d + 4 * (1 / 4096 : ℝ) ^ 2) ^ 2) :
    r ≥ m - 2 * d - 40 * (1 / 4096 : ℝ) ^ 4 := by
  have hsqrt : √(2 : ℝ) ≤ 3 / 2 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hl' : l ≤ 6 * (1 / 4096 : ℝ) ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hsqrt (by positivity : 0 ≤ (1 / 4096 : ℝ) ^ 4)]
  nlinarith [Real.sq_sqrt hd, sq_nonneg (√d - 4 * (1 / 4096 : ℝ) ^ 2)]

end Papers.LowTotalDegree.Grid
