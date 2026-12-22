module

public import Papers.LowTotalDegree.GridStrategyMixed
public import Papers.LowTotalDegree.GridTableDecode
import Mathlib.Tactic

/-! Proposition (grid:transfer), with the true axis and hidden-slot
independent-pair experiments and both projective measurements on the original factors. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison MixedRounding
open _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators

variable {F S N H I L : Type} [Fintype F] [Nonempty F] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H] [Fintype I]
  [Fintype L] [Nonempty L] {m : ℕ}

open scoped Classical in
theorem grid_transfer (hm : 0 < m) (base : F) (C : Finset (F → S)) (hC₀ : C.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (hsmall : 64 * (m : ℝ) * α ≤ 1)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (A : Fin m → Point m F → C → Matrix N N ℂ) (hA : ∀ i q, IsPOVM (A i q))
    (U : OrderedPoints m F → (S × S) → Matrix N N ℂ) (hU : ∀ t, IsPOVM (U t))
    (B : Point m F → S → Matrix H H ℂ) (hB : ∀ q, IsPOVM (B q))
    (Z : I → Matrix N H ℂ) (hZ : (rightDensity Z).trace = 1)
    (ev : L → Point m F → S) (hinj : Function.Injective ev)
    (hev : ∀ l, IsTensorWord (↑C : Set (F → S)) (ev l))
    {R : ℝ} (hR : 0 ≤ R) (hrob : ∀ f, ∃ l, distance (ev l) f ≤ R * axisCodeDistance C hC₀ f) :
    let δa := 𝔼 t : AxisSingle m F,
      lossSum Z (axisEvaluationMeasurement base A (fun _ _ g => g.val) t) (B t.2)
    let δp := 𝔼 t : HiddenPair (Point m F), lossSum Z (gridPairEvaluation U t) (B (hiddenTested t))
    let ε := (m : ℝ) * δa + δp
    let bound := 256 * ((1 + R) * (2 : ℝ) ^ 130 * ε + δa)
    ∃ (P : L → Matrix N N ℂ) (Q : L → Matrix H H ℂ), IsProjMeas P ∧ IsProjMeas Q ∧
      (𝔼 q : Point m F, lossSum Z (grp ev P q) (B q)) ≤ bound ∧
      lossSum Z P Q ≤ bound ∧
      wholeAxisLoss base A (fun _ _ g => g.val) ev Z Q ≤ bound := by
  let AX := axisEvaluationMeasurement base A (fun _ _ (g : C) => g.val)
  let δa := 𝔼 t : AxisSingle m F, lossSum Z (AX t) (B t.2)
  let δp := 𝔼 t : HiddenPair (Point m F), lossSum Z (gridPairEvaluation U t) (B (hiddenTested t))
  let ε := (m : ℝ) * δa + δp
  let r := (1 + R) * (2 ^ 130 * ε)
  have hsep : ∀ f ∈ (↑C : Set (F → S)), ∀ g ∈ (↑C : Set (F → S)),
      f ≠ g → 1 - α ≤ distance f g := fun f hf g hg => hC f hf g hg
  obtain ⟨T, hT, hcost⟩ := grid_table_mixed hm base hα hsmall hsep
    A hA (fun _ _ g => g.val) (fun _ _ g => g.property) U hU B hB Z
  choose decode hdecode using hrob
  obtain ⟨Q, hQ, hQcost⟩ := grid_decode_POVM hm base C hC₀ A hA Z T hT decode ev hR hdecode
  have hd₀ : 0 ≤ δa := expect_nonneg fun t _ => lossSum_nonneg Z
    (Merge.group_isPOVM (fun a (g : C) => g.val a) (hA t.1 (axisKey base t.1 t.2)) (t.2 t.1))
    (hB t.2)
  have hQcost' : (𝔼 t : AxisSingle m F, lossSum Z (AX t) (grp ev Q t.2)) ≤ r :=
    hQcost.trans (mul_le_mul_of_nonneg_left hcost (by positivity))
  have hAE : (∑ t : AxisSingle m F, axisPointWeight m F t * lossSum Z (AX t) (B t.2)) = δa :=
    axisPointWeight_expect _
  have hPE : (∑ t : AxisSingle m F, axisPointWeight m F t * lossSum Z (AX t) (grp ev Q t.2)) ≤ r :=
    (axisPointWeight_expect _).le.trans hQcost'
  obtain ⟨P', Q', hP', hQ', h1, h2, h3⟩ :=
    grid_original_space_finalize hm base hα hsmall hsep A hA (fun _ _ g => g.val)
      (fun _ _ g => g.property) ev hinj hev hB Z hZ hQ hd₀ hAE hPE
  change ∃ (P : L → Matrix N N ℂ) (Q : L → Matrix H H ℂ), IsProjMeas P ∧ IsProjMeas Q ∧
    (𝔼 q : Point m F, lossSum Z (grp ev P q) (B q)) ≤ 256 * ((1 + R) * 2 ^ 130 * ε + δa) ∧
    lossSum Z P Q ≤ 256 * ((1 + R) * 2 ^ 130 * ε + δa) ∧
    wholeAxisLoss base A (fun _ _ g => g.val) ev Z Q ≤ 256 * ((1 + R) * 2 ^ 130 * ε + δa)
  rw [mul_assoc (1 + R)]
  exact ⟨P', Q', hP', hQ', h1, h2, h3⟩

end Papers.LowTotalDegree.Grid
