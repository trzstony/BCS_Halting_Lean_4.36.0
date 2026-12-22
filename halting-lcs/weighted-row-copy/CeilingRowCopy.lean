import WeightedRowCopy
import ExplicitCompiler

/-! The row counts used in the value transport are the executable
ceiling counts of ExplicitCompiler.uniformize. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped BigOperators
open Finset QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting

namespace HaltingLCS.WeightedRowCopy

open ExplicitCompiler

noncomputable section

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V]

def Weight.realValue (w : Weight) : ℝ := (w.num : ℝ) / (w.den : ℝ)

def multiplicity (w : X → Weight) (x : X) : ℕ := copies (Fintype.card X) (w x)

theorem weight_nonneg (w : Weight) : 0 ≤ Weight.realValue w := by unfold Weight.realValue; positivity

theorem multiplicity_bounds (w : X → Weight) (x : X) (hd : 0 < (w x).den) :
    (Fintype.card X : ℝ) * Weight.realValue (w x) ≤ multiplicity w x ∧
      (multiplicity w x : ℝ) ≤ (Fintype.card X : ℝ) * Weight.realValue (w x) + 1 := by
  have hdR : 0 < ((w x).den : ℝ) := by exact_mod_cast hd
  obtain ⟨hlo, hhi⟩ := ceilDiv_mul_bounds (n := Fintype.card X * (w x).num) hd
  constructor
  · have lo : (Fintype.card X : ℝ) * (w x).num ≤ (w x).den * (multiplicity w x : ℝ) := by
      exact_mod_cast hlo
    rw [Weight.realValue, ← mul_div_assoc, div_le_iff₀ hdR, mul_comm _ ((w x).den : ℝ)]
    exact lo
  · have hu : (w x).den * (multiplicity w x : ℝ) ≤
      (Fintype.card X : ℝ) * (w x).num + (w x).den := by
      have hi : (w x).den * multiplicity w x ≤ Fintype.card X * (w x).num + (w x).den :=
        hhi.trans (Nat.sub_le _ _)
      exact_mod_cast hi
    calc
      (multiplicity w x : ℝ) ≤
          ((Fintype.card X : ℝ) * (w x).num + (w x).den) / (w x).den :=
        (le_div_iff₀ hdR).2 (by simpa only [mul_comm (multiplicity w x : ℝ)] using hu)
      _ = _ := by rw [add_div, div_self hdR.ne', mul_div_assoc, Weight.realValue]

theorem multiplicity_pos [Nonempty X] (w : X → Weight) (x : X)
    (hd : 0 < (w x).den) (hp : 0 < (w x).num) : 0 < multiplicity w x := by
  have hr : 0 < (Fintype.card X : ℝ) * Weight.realValue (w x) := by
    apply mul_pos (by exact_mod_cast Fintype.card_pos)
    unfold Weight.realValue
    positivity
  exact_mod_cast hr.trans_le (multiplicity_bounds w x hd).1

theorem occurrence_card (w : X → Weight) :
    Fintype.card (Occurrence (multiplicity w)) = ∑ x, multiplicity w x := by
  rw [Fintype.card_sigma]
  simp

theorem occurrence_card_bounds (w : X → Weight)
    (hd : ∀ x, 0 < (w x).den) (hp : ∑ x, Weight.realValue (w x) = 1) :
    Fintype.card X ≤ Fintype.card (Occurrence (multiplicity w)) ∧
      Fintype.card (Occurrence (multiplicity w)) ≤ 2 * Fintype.card X := by
  have hlo := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset X)) => (multiplicity_bounds w x (hd x)).1
  have hhi := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset X)) => (multiplicity_bounds w x (hd x)).2
  rw [← Finset.mul_sum, hp, mul_one, ← Nat.cast_sum, ← occurrence_card] at hlo
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.cast_sum, ← occurrence_card, ← two_mul] at hhi
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

theorem half_marginal [Nonempty X] (w : X → Weight)
    (hd : ∀ x, 0 < (w x).den) (hp : ∑ x, Weight.realValue (w x) = 1) (x : X) :
    1 / 2 * Weight.realValue (w x) ≤
      (multiplicity w x : ℝ) / Fintype.card (Occurrence (multiplicity w)) := by
  obtain ⟨hlo, hhi⟩ := occurrence_card_bounds w hd hp
  have hcard : 0 < Fintype.card (Occurrence (multiplicity w)) :=
    Fintype.card_pos.trans_le hlo
  have hm : (0 : ℝ) < Fintype.card (Occurrence (multiplicity w)) := by exact_mod_cast hcard
  have h2 : (Fintype.card (Occurrence (multiplicity w)) : ℝ) ≤ 2 * Fintype.card X := by
    exact_mod_cast hhi
  apply (le_div_iff₀ hm).2
  calc
    _ ≤ (1 / 2 * Weight.realValue (w x)) * (2 * Fintype.card X) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (weight_nonneg _))
    _ = (Fintype.card X : ℝ) * Weight.realValue (w x) := by ring
    _ ≤ _ := (multiplicity_bounds w x (hd x)).1

theorem occurrences_nonempty [Nonempty X] (w : X → Weight)
    (hd : ∀ x, 0 < (w x).den) (hpos : ∀ x, 0 < (w x).num) :
    Nonempty (Occurrence (multiplicity w)) :=
  let x : X := Classical.choice inferInstance
  ⟨⟨x, 0, multiplicity_pos w x (hd x) (hpos x)⟩⟩

/-- The fixed multiplicities preserve at least half the gap of the
original rational law, even for different POVMs on every copy. -/
theorem ceiling_value_gap [Nonempty X] (D : BaseGame.Layout X V) (w : X → Weight)
    (hd : ∀ x, 0 < (w x).den) (hpos : ∀ x, 0 < (w x).num)
    (hp : ∑ x, Weight.realValue (w x) = 1) {g : ℝ}
    (hgap : entangledValue (weighted D (Weight.realValue ∘ w)
      (fun _ => weight_nonneg _) hp) ≤ 1 - g) :
    letI := occurrences_nonempty w hd hpos
    entangledValue (BaseGame.game (copied D (multiplicity w))) ≤ 1 - g / 2 := by
  letI := occurrences_nonempty w hd hpos
  have hg : g ≤ 1 := by
    have h := (entangledValue_nonneg (weighted D (Weight.realValue ∘ w)
      (fun _ => weight_nonneg _) hp)).trans hgap
    linarith
  have hh := value_gap (D := D) (n := multiplicity w) (p := Weight.realValue ∘ w)
    (fun _ => weight_nonneg _) hp (fun x => multiplicity_pos w x (hd x) (hpos x))
    (c := 1 / 2) (g := g) (by norm_num) (by linarith) (half_marginal w hd hp) hgap
  convert hh using 1
  ring

end

end HaltingLCS.WeightedRowCopy
