module

public import Papers.LowTotalDegree.TupleSampling
import Mathlib.Tactic

/-! The eight-way sampler, exact bounds on the line/prediction/identity tests, and
the final rejection budget in the five-prediction answer reduction of `main.tex`. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling

/-- The five prediction cases are exactly tags 1–5. Tag 0 is the line case and
tags 6–7 have no prediction. -/
def predictionTag (i : Fin 5) : Fin 8 := ⟨i.val + 1, by omega⟩

theorem predictionTag_injective : Function.Injective predictionTag := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  simp only [predictionTag] at e
  omega

/-- The visible part of each prediction question. The first two branches see only
the corresponding original question and address; the other three see seed and
address. The line/dummy branches do not reveal the checked point either. -/
inductive AliceView (U X₁ X₂ V : Type) (Y : Fin 5 → Type)
  | line (u : U) (v representative : V)
  | left (x : X₁) (y : Y 0)
  | right (x : X₂) (y : Y 1)
  | auxiliary (i : Fin 5) (u : U) (y : Y i)
  | dummy (t : Fin 8)

def predictionView {U X₁ X₂ V : Type} {Y : Fin 5 → Type} (L₁ : U → X₁) (L₂ : U → X₂)
    (i : Fin 5) (u : U) (y : Y i) : AliceView U X₁ X₂ V Y :=
  if h₁ : i = 0 then AliceView.left (L₁ u) (h₁ ▸ y)
  else if h₂ : i = 1 then AliceView.right (L₂ u) (h₂ ▸ y)
  else AliceView.auxiliary i u y

@[simp] theorem predictionView_left {U X₁ X₂ V : Type} {Y : Fin 5 → Type}
    (L₁ : U → X₁) (L₂ : U → X₂) (u : U) (y : Y 0) :
    predictionView (V := V) L₁ L₂ 0 u y = AliceView.left (L₁ u) y := by simp [predictionView]

@[simp] theorem predictionView_right {U X₁ X₂ V : Type} {Y : Fin 5 → Type}
    (L₁ : U → X₁) (L₂ : U → X₂) (u : U) (y : Y 1) :
    predictionView (V := V) L₁ L₂ 1 u y = AliceView.right (L₂ u) y := by
  simp [predictionView, show (1 : Fin 5) ≠ 0 by decide]

theorem predictionView_auxiliary {U X₁ X₂ V : Type} {Y : Fin 5 → Type}
    (L₁ : U → X₁) (L₂ : U → X₂) {i : Fin 5} (h₁ : i ≠ 0) (h₂ : i ≠ 1) (u : U) (y : Y i) :
    predictionView (V := V) L₁ L₂ i u y = AliceView.auxiliary i u y := by
  simp [predictionView, h₁, h₂]

/-- The independent uniform tag together with any normalized source of the other
draws. Checking the identity on every branch costs no extra factor of eight. -/
theorem eight_branch_budget {δ r lineFail : ℝ} {predFail : Fin 5 → ℝ}
    {reject : Fin 8 → ℝ} (hn : ∀ t, 0 ≤ reject t)
    (hd : (∑ t, reject t) / 8 ≤ δ)
    (hr : ∀ t, r ≤ reject t)
    (hl : lineFail ≤ reject 0)
    (hp : ∀ i, predFail i ≤ reject (predictionTag i)) :
    r ≤ δ ∧ lineFail ≤ 8 * δ ∧ (∑ i, predFail i) ≤ 8 * δ := by
  have htot : (∑ t, reject t) ≤ 8 * δ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hsum := sum_le_sum (s := (univ : Finset (Fin 8))) (fun t _ => hr t)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith
  · have hsum : reject 0 ≤ ∑ t, reject t := single_le_sum (fun t _ => hn t) (mem_univ _)
    linarith
  · calc
      _ ≤ ∑ i, reject (predictionTag i) := sum_le_sum fun i _ => hp i
      _ = ∑ t ∈ univ.image predictionTag, reject t := by
        rw [sum_image (fun _ _ _ _ h => predictionTag_injective h)]
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => hn t)).trans htot

/-- The polynomial identity test uses field size at least twice its degree, so
the smaller degree ratio in the five coordinate-block tests is at most a tenth. -/
theorem prediction_gap {q s d : ℕ} (hq : 0 < q) (h : 2 * (3 * s + 3 + 5 * d) ≤ q) :
    (9 : ℝ) / 10 ≤ 1 - (d : ℝ) / q := by
  have h' : (10 * d : ℝ) ≤ q := by exact_mod_cast (show 10 * d ≤ q by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hb : (d : ℝ) / q ≤ 1 / 10 := (div_le_iff₀ hq').mpr (by linarith)
  linarith

/-- The last displayed calculation, with the manuscript's exact constants.
Here `h₁,h₂` are cross-seed comparison losses and `γ` is the loss before
removing the extra seed information. -/
theorem prediction_rejection_constant {δ K ρ A e Δ γ h₁ h₂ a₁ a₂ loss : ℝ}
    (hρ : ρ ≤ δ) (hA : A ≤ 8 * δ) (he : e ≤ 16 * K * δ)
    (hΔ : (9 : ℝ) / 10 ≤ Δ) (hn : 0 ≤ 30 * e + 3 * A)
    (hγ : γ ≤ 2 * ρ + 3 * e + (30 * e + 3 * A) / Δ)
    (hh₁ : h₁ ≤ 9 * (e + a₁)) (hh₂ : h₂ ≤ 9 * (e + a₂))
    (ha : a₁ + a₂ ≤ A) (hl : loss ≤ 3 * (γ + 4 * h₁ + 4 * h₂)) :
    loss ≤ (950 + 5200 * K) * δ := by
  have hb : (30 * e + 3 * A) / Δ ≤ (30 * e + 3 * A) / ((9 : ℝ) / 10) :=
    div_le_div_of_nonneg_left hn (by norm_num) hΔ
  have hmid : loss ≤ 6 * ρ + 118 * A + 325 * e := by linarith
  linarith

end Papers.LowTotalDegree.Tuple
