module

public import Papers.LowTotalDegree.GridTransfer
public import Papers.LowTotalDegree.GridReverseRoles
import Mathlib.Tactic

/-! Both role directions use the same two decoded measurements. The only
input from the outer sampler is its exact decomposition into the retained
experiments and the nonnegative contribution of the unused branches. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison MixedRounding
open _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators

theorem grid_polynomial_role_budget {x e d : ℝ} (hx : 1 ≤ x) (he : 0 ≤ e)
    (_hd : 0 ≤ d) (hd' : d ≤ 32 * x ^ 8) :
    let B := 256 * ((1 + d) * (2 : ℝ) ^ 130 * (6 * x * e) + 6 * e)
    B ≤ (2 : ℝ) ^ 155 * x ^ 9 * e ∧
      3 * (9 * e + 2 * B) ≤ (2 : ℝ) ^ 155 * x ^ 9 * e ∧
      6 * (6 * e + 3 * (9 * e + 2 * B) + B) ≤ (2 : ℝ) ^ 155 * x ^ 9 * e := by
  dsimp only
  have hx₀ : 0 ≤ x := by linarith
  have hx₈ : 1 ≤ x ^ 8 := one_le_pow₀ hx
  have hx₉ : 1 ≤ x ^ 9 := one_le_pow₀ hx
  have hd₁ : 1 + d ≤ 33 * x ^ 8 := by linarith
  have hE : e ≤ x ^ 9 * e := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hx₉ he)
  have hB : 256 * ((1 + d) * (2 : ℝ) ^ 130 * (6 * x * e) + 6 * e) ≤
      (2 : ℝ) ^ 146 * x ^ 9 * e := by
    have h := mul_le_mul_of_nonneg_right hd₁
      (show 0 ≤ (2 : ℝ) ^ 130 * (6 * x * e) by positivity)
    have h' : (1 + d) * (2 : ℝ) ^ 130 * (6 * x * e) ≤
        (33 * 2 ^ 130 * 6) * (x ^ 9 * e) := calc
      _ ≤ (33 * x ^ 8) * ((2 : ℝ) ^ 130 * (6 * x * e)) := by
        simpa only [mul_assoc] using h
      _ = _ := by ring
    calc
      _ ≤ 256 * ((33 * 2 ^ 130 * 6) * (x ^ 9 * e) + 6 * (x ^ 9 * e)) := by
        gcongr
      _ ≤ _ := by
        have hs : 256 * ((33 * (2 : ℝ) ^ 130 * 6) * (x ^ 9 * e) + 6 * (x ^ 9 * e)) =
            (256 * (33 * 2 ^ 130 * 6 + 6)) * (x ^ 9 * e) := by ring
        rw [hs, mul_assoc ((2 : ℝ) ^ 146)]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hP : 0 ≤ x ^ 9 * e := by positivity
  constructor
  · exact hB.trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hP)
  · constructor
    · nlinarith only [hE, hB, hP]
    · nlinarith only [hE, hB, hP]

section

variable {F S N H I L : Type} [Fintype F] [Nonempty F] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H] [Fintype I]
  [Fintype L] [Nonempty L] {m : ℕ}

open scoped Classical in
theorem grid_verifier_transfer_roles (hm : 0 < m) (base : F) (C : Finset (F → S))
    (hC₀ : C.Nonempty) {α : ℝ} (hα : 0 ≤ α) (hsmall : 64 * (m : ℝ) * α ≤ 1)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (A : Fin m → Point m F → C → Matrix N N ℂ) (hA : ∀ i q, IsPOVM (A i q))
    (U : OrderedPoints m F → (S × S) → Matrix N N ℂ) (hU : ∀ t, IsPOVM (U t))
    (B : Point m F → S → Matrix H H ℂ) (hB : ∀ q, IsPOVM (B q))
    (Apt : Point m F → S → Matrix N N ℂ) (hApt : ∀ q, IsPOVM (Apt q))
    (Bax : Fin m → Point m F → C → Matrix H H ℂ) (hBax : ∀ i q, IsPOVM (Bax i q))
    (Z : I → Matrix N H ℂ) (hZ : (rightDensity Z).trace = 1)
    (ev : L → Point m F → S) (hinj : Function.Injective ev)
    (hev : ∀ l, IsTensorWord (↑C : Set (F → S)) (ev l))
    {R : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 32 * (m : ℝ) ^ 8)
    (hrob : ∀ f, ∃ l, distance (ev l) f ≤ R * axisCodeDistance C hC₀ f)
    {δ rest : ℝ} (hrest : 0 ≤ rest)
    (hδ : δ =
      (𝔼 t : AxisSingle m F,
        lossSum Z (axisEvaluationMeasurement base A (fun _ _ g => g.val) t) (B t.2)) / 6 +
      (𝔼 t : AxisSingle m F,
        lossSum Z (Apt t.2) (axisEvaluationMeasurement base Bax (fun _ _ g => g.val) t)) / 6 +
      (𝔼 t : HiddenPair (Point m F), lossSum Z (gridPairEvaluation U t) (B (hiddenTested t))) /
        (6 * m) +
      (𝔼 x, lossSum Z (Apt x) (B x)) / 9 + rest) :
    let E := (2 : ℝ) ^ 155 * (m : ℝ) ^ 9 * δ
    ∃ (P : L → Matrix N N ℂ) (Q : L → Matrix H H ℂ), IsProjMeas P ∧ IsProjMeas Q ∧
      (𝔼 x, lossSum Z (grp ev P x) (B x)) ≤ E ∧ lossSum Z P Q ≤ E ∧
      wholeAxisLoss base A (fun _ _ g => g.val) ev Z Q ≤ E ∧
      (𝔼 x, lossSum Z (Apt x) (grp ev Q x)) ≤ E ∧
      wholeAxisLoss base Bax (fun _ _ g => g.val) ev (fun j => (Z j)ᴴ) P ≤ E := by
  let a := 𝔼 t : AxisSingle m F,
    lossSum Z (axisEvaluationMeasurement base A (fun _ _ g => g.val) t) (B t.2)
  let b := 𝔼 t : AxisSingle m F,
    lossSum Z (Apt t.2) (axisEvaluationMeasurement base Bax (fun _ _ g => g.val) t)
  let p := 𝔼 t : HiddenPair (Point m F), lossSum Z (gridPairEvaluation U t) (B (hiddenTested t))
  let s := 𝔼 x, lossSum Z (Apt x) (B x)
  let η := 256 * ((1 + R) * (2 : ℝ) ^ 130 * (6 * m * δ) + 6 * δ)
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have ha : 0 ≤ a := expect_nonneg fun t _ => lossSum_nonneg Z
    (Merge.group_isPOVM (fun x (g : C) => g.val x) (hA t.1 (axisKey base t.1 t.2)) (t.2 t.1))
    (hB t.2)
  have hb : 0 ≤ b := expect_nonneg fun t _ => lossSum_nonneg Z (hApt t.2)
    (Merge.group_isPOVM (fun x (g : C) => g.val x) (hBax t.1 (axisKey base t.1 t.2)) (t.2 t.1))
  have hp : 0 ≤ p := expect_nonneg fun t _ => by
    refine lossSum_nonneg Z ?_ (hB _)
    exact Merge.group_isPOVM (fun (b : Bool) (out : S × S) => if b then out.2 else out.1)
      (hU t.2) t.1
  have hs : 0 ≤ s := expect_nonneg fun x _ => lossSum_nonneg Z (hApt x) (hB x)
  change δ = a / 6 + b / 6 + p / (6 * m) + s / 9 + rest at hδ
  have hδ₀ : 0 ≤ δ := by rw [hδ]; positivity
  obtain ⟨hap, hb', hs'⟩ := grid_branch_budgets hm₀ ha hb hp hs hrest hδ
  have ha' : a ≤ 6 * δ := by
    apply le_of_mul_le_mul_left _ hm₀
    nlinarith only [hap, hp]
  have hsep (f : F → S) (hf : f ∈ (↑C : Set (F → S))) (g : F → S)
      (hg : g ∈ (↑C : Set (F → S))) (hne : f ≠ g) : (1 : ℝ) / 2 ≤ distance f g := by
    have hma := mul_le_mul_of_nonneg_right hm₁ hα
    linarith only [hC f hf g hg hne, hma, hsmall]
  obtain ⟨P, Q, hP, hQ, hpoint, htable, haxis⟩ :=
    grid_transfer hm base C hC₀ hα hsmall hC A hA U hU B hB Z hZ ev hinj hev hR hrob
  have hη : 256 * ((1 + R) * (2 : ℝ) ^ 130 * ((m : ℝ) * a + p) + a) ≤ η := by
    dsimp only [η]
    gcongr
  have hrev := grid_reversed_roles hm base hsep (fun _ _ (g : C) => g.val)
    (fun _ _ g => g.property) ev hev Z hApt hB
    (ResidualBoost.projMeas_isPOVM hP) (ResidualBoost.projMeas_isPOVM hQ) hBax
    (hpoint.trans hη) (htable.trans hη) hs' hb'
  obtain ⟨hη', hp', ha''⟩ := grid_polynomial_role_budget hm₁ hδ₀ hR hR'
  exact ⟨P, Q, hP, hQ, hpoint.trans (hη.trans hη'), htable.trans (hη.trans hη'),
    haxis.trans (hη.trans hη'), hrev.1.trans hp', hrev.2.trans ha''⟩

end
end Papers.LowTotalDegree.Grid
