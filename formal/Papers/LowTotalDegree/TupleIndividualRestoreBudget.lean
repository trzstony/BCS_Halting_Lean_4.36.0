module

public import Papers.LowTotalDegree.TupleIndividualVerifier
import Mathlib.Tactic

/-! The unreduced error bounds before restoring raw point replies. These keep
the slack needed for malformed strings in the original point measurements. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd StrategyMatrix DiagonalSampling
open BCSHalting.RecoveryDistance (prob_mono prob_map prob_union_le prob_nonneg chain3)
open scoped ComplexOrder

section Relabel

variable {X S ι κ : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "W" => (X → S)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Retain the separate point-branch and offending-axis costs instead of
rounding immediately to the common bound. -/
theorem individual_degree_relabel_errors {ρ : Density} (hρ : ρ.PosSemidef)
    (A : X → POVM S ι) (B : X → POVM S κ) (P : POVM W ι) (Q : POVM W κ)
    (hP : IsProjPOVM P) (hQ : IsProjPOVM Q) (bad : W → Prop) (zero : W) (hz : ¬bad zero)
    {ε p w : ℝ}
    (hPoint : avg univ (fun x => MixedBlock.prob ρ (A x) (B x) (· ≠ ·)) ≤ p)
    (hOne : avg univ (fun x => MixedBlock.prob ρ P (B x) (fun g b => g x ≠ b)) ≤ ε)
    (hBoth : MixedBlock.prob ρ P Q (· ≠ ·) ≤ ε)
    (hBad : MixedBlock.prob ρ P Q (fun _ g => bad g) ≤ w) :
    ∃ GA : POVM W ι, ∃ GB : POVM W κ, IsProjPOVM GA ∧ IsProjPOVM GB ∧
      (∀ g, bad g → GA.effect g = 0 ∧ GB.effect g = 0) ∧
      avg univ (fun x => MixedBlock.prob ρ GA (B x) (fun g b => g x ≠ b)) ≤
        2 * ε + w ∧
      avg univ (fun x => MixedBlock.prob ρ (A x) GB (fun a g => a ≠ g x)) ≤
        3 * (p + 2 * ε) + w ∧
      MixedBlock.prob ρ GA GB (· ≠ ·) ≤ ε := by
  classical
  let rel (g : W) := if bad g then zero else g
  let GA := mapOutcome rel P
  let GB := mapOutcome rel Q
  have hsup (g : W) (hg : bad g) (x : W) : rel x ≠ g := by
    by_cases hx : bad x
    · simpa only [rel, ite_eq_left hx] using (fun h : zero = g => hz (h ▸ hg))
    · simpa only [rel, ite_eq_right hx] using (fun h : x = g => hx (h ▸ hg))
  have hBadA : MixedBlock.prob ρ P Q (fun g _ => bad g) ≤ w + ε := by
    have hu := prob_union_le hρ P Q (bad := fun g _ => bad g) (bad₁ := fun _ g => bad g)
      (bad₂ := (· ≠ ·)) (fun g j hg => by
        by_cases h : g = j
        · exact Or.inl (h ▸ hg)
        · exact Or.inr h)
    linarith
  have hLeft (x : X) : MixedBlock.prob ρ GA (B x) (fun g b => g x ≠ b) ≤
      MixedBlock.prob ρ P (B x) (fun g b => g x ≠ b) +
        MixedBlock.prob ρ P Q (fun g _ => bad g) := by
    have heq := prob_map hρ P (B x) rel id (fun g b => g x ≠ b)
    rw [mapOutcome_id] at heq
    rw [heq]
    have hu := prob_union_le hρ P (B x) (bad := fun g b => rel g x ≠ b)
      (bad₁ := fun g b => g x ≠ b) (bad₂ := fun g _ => bad g)
      (fun g b hg => by by_cases hh : bad g <;> simp_all [rel])
    rwa [left_event_marginal, ← left_event_marginal ρ P Q] at hu
  have hAg (x : X) : MixedBlock.prob ρ (A x) Q (fun b g => b ≠ g x) ≤
      3 * (MixedBlock.prob ρ (A x) (B x) (· ≠ ·) +
        MixedBlock.prob ρ P (B x) (fun g b => g x ≠ b) +
        MixedBlock.prob ρ P Q (· ≠ ·)) := by
    have hs := prediction_chain (I := Unit) hρ (fun z g _ => g z) x ()
      (A x) P (mapOutcome (fun b : S => fun _ : Unit => b) (B x)) Q
    have h₁ := prob_map hρ (A x) (B x) id (fun b : S => fun _ : Unit => b)
      (fun b v => b ≠ v ())
    rw [mapOutcome_id] at h₁
    have h₂ := prob_map hρ P (B x) id (fun b : S => fun _ : Unit => b)
      (fun g v => (fun _ : Unit => g x) ≠ v)
    rw [mapOutcome_id] at h₂
    rw [h₁, h₂] at hs
    have heq (b c : S) : (fun _ : Unit => b) = (fun _ : Unit => c) ↔ b = c :=
      ⟨fun h => congrFun h (), fun h => congrArg (fun y (_ : Unit) => y) h⟩
    simpa only [ne_eq, heq, id_eq] using hs
  have hRight (x : X) :
      MixedBlock.prob ρ (A x) GB (fun b g => b ≠ g x) ≤
        MixedBlock.prob ρ (A x) Q (fun b g => b ≠ g x) +
          MixedBlock.prob ρ P Q (fun _ g => bad g) := by
    have he := prob_map hρ (A x) Q id rel (fun b g => b ≠ g x)
    rw [mapOutcome_id] at he
    change MixedBlock.prob ρ (A x) GB _ = _ at he
    rw [he]
    have hu := prob_union_le hρ (A x) Q (bad := fun b g => b ≠ rel g x)
      (bad₁ := fun b g => b ≠ g x) (bad₂ := fun _ g => bad g)
      (fun b g hg => by by_cases hh : bad g <;> simp_all [rel])
    have hSame : MixedBlock.prob ρ (A x) Q (fun _ g => bad g) =
        MixedBlock.prob ρ P Q (fun _ g => bad g) := by
      exact (right_mass ρ (A x) Q bad).trans (right_mass ρ P Q bad).symm
    rwa [hSame] at hu
  have hga : MixedBlock.prob ρ GA GB (· ≠ ·) ≤ ε := by
    change MixedBlock.prob ρ (mapOutcome rel P) (mapOutcome rel Q) (· ≠ ·) ≤ ε
    rw [prob_map hρ]
    exact (prob_mono hρ P Q (fun g j hn hh => hn (congrArg rel hh))).trans hBoth
  refine ⟨GA, GB, mapOutcome_isProj _ _ hP, mapOutcome_isProj _ _ hQ, ?_, ?_, ?_, ?_⟩
  · intro g hg
    constructor <;> simp [GA, GB, hsup _ hg]
  · have hb := avg_mono univ (fun x (_ : x ∈ (univ : Finset X)) => hLeft x)
    simp only [avg_add, avg_const (univ_nonempty : (univ : Finset X).Nonempty)] at hb
    linarith only [hb, hOne, hBadA]
  · have hb := avg_mono univ (fun x (_ : x ∈ (univ : Finset X)) => (hRight x).trans
      (add_le_add (hAg x) le_rfl))
    simp only [avg_add, avg_scale, avg_const (univ_nonempty : (univ : Finset X).Nonempty)] at hb
    linarith only [hb, hBoth, hOne, hPoint, hBad]
  · exact hga

end Relabel

section AxisRestore

variable {F I L ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
  [Fintype L] [Nonempty L] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d D : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (I → F)
local notation "Word" => (Pt → Sym)
local notation "Axis" => (I → Fin (d + 1) → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

private theorem avg_sum_restore {J S : Type} [Fintype J] [Fintype S] (f : J → S → ℝ) :
    avg univ (fun j => ∑ s, f j s) = ∑ s, avg univ (fun j => f j s) := by
  simp only [avg, ← Finset.sum_div]
  congr 1
  exact sum_comm

private theorem axis_zero_good (hq : D < Fintype.card F) :
    IndividualTuple (d := d) hq (0 : Word) := by
  classical
  have hCode : (0 : Pt → F) ∈ EndToEnd.code F (m + 1) D := by
    simp only [EndToEnd.code, mem_filter, mem_univ, true_and]
    exact ⟨0, by simp, by simp⟩
  have hw : (0 : Word) ∈ tupleCode F I (m + 1) D := (mem_tupleCode _).mpr fun _ => hCode
  refine ⟨hw, fun i j => ?_⟩
  let w : {f // f ∈ EndToEnd.code F (m + 1) D} := ⟨0, hCode⟩
  have hh := RevisedTensor.code_label_unique hq w
  have hzero : axisTupleLabel hq (0 : Word) i = 0 := by
    exact hh.unique
      ⟨axisTupleLabel_degree hq (0 : Word) i,
        fun x => (axisTupleLabel_eval hq (0 : Word) hw i x).symm⟩
      ⟨by simp, by simp [w]⟩
  simp [hzero]

set_option maxHeartbeats 1500000 in
-- Assembling the finite masked masses requires nested function-alphabet rewriting.
/-- The exact constant of the manuscript's individual-degree correction, after
the initial diagonal total-degree extraction. No extra axis soundness input is
used; only the losses of the tested comparisons and the recovered tuple. -/
theorem individual_degree_axis_before_restore [Nonempty I] {ρ : Density} (hρ : ρ.PosSemidef)
    (hq : 2 * D + 1 ≤ Fintype.card F)
    (M : L → Fin (m + 1) → (Fin m → F) → POVM Axis ι)
    (A : Pt → POVM Sym ι) (B : Pt → POVM Sym κ)
    (P : POVM Word ι) (Q : POVM Word κ)
    (hM : ∀ l j y, IsProjPOVM (M l j y)) (hB : ∀ x, IsProjPOVM (B x))
    (hP : IsProjPOVM P) (hQ : IsProjPOVM Q)
    (hSupport : ∀ w, w ∉ tupleCode F I (m + 1) D → Q.effect w = 0)
    {e δ : ℝ}
    (hPoint : avg univ (fun x => MixedBlock.prob ρ (A x) (B x) (· ≠ ·)) ≤ 9 * δ)
    (he₁ : avg univ (fun x => MixedBlock.prob ρ P (B x) (fun g b => g x ≠ b)) ≤ e)
    (he₂ : MixedBlock.prob ρ P Q (· ≠ ·) ≤ e)
    (hAxis : individualAxisLoss ρ M B ≤ 9 * (m + 1 : ℕ) * δ) :
    ∃ GA : POVM Word ι, ∃ GB : POVM Word κ, IsProjPOVM GA ∧ IsProjPOVM GB ∧
      (∀ w, ¬IndividualTuple (d := d) (show D < Fintype.card F by omega) w →
        GA.effect w = 0 ∧ GB.effect w = 0) ∧
      avg univ (fun x => MixedBlock.prob ρ GA (B x) (fun w b => w x ≠ b)) ≤
        38 * e + 216 * (m + 1 : ℕ) * δ ∧
      avg univ (fun x => MixedBlock.prob ρ (A x) GB (fun a w => a ≠ w x)) ≤
        42 * e + 216 * (m + 1 : ℕ) * δ + 27 * δ ∧
      MixedBlock.prob ρ GA GB (· ≠ ·) ≤ e := by
  classical
  have hq' : D < Fintype.card F := by omega
  let badWord (w : Word) := ∃ i j, d < (axisTupleLabel hq' w i).degreeOf j
  let bad : Finset Word := univ.filter badWord
  have hb (w : Word) : w ∈ bad ↔ badWord w := by simp [bad]
  let i (w : Word) := if hw : badWord w then hw.choose else Classical.choice inferInstance
  let j (w : Word) : Fin (m + 1) := if hw : badWord w then hw.choose_spec.choose else 0
  have hOff (w : Word) (hw : w ∈ bad) :
      d < (axisTupleLabel hq' w (i w)).degreeOf (j w) := by
    have h := (hb w).mp hw
    simpa only [i, j, dite_eq_left h] using h.choose_spec.choose_spec
  have hLower (l : L) := actual_axis_bad_mass_lower hρ (M l) Q P hq' hSupport bad i j hOff
  have hl := avg_mono univ fun l (_ : l ∈ (univ : Finset L)) => hLower l
  rw [avg_const (univ_nonempty : (univ : Finset L).Nonempty), avg_sum_restore] at hl
  have hu := actual_bad_axis_mass_upper hρ M B P Q hM hB hP hQ bad j he₁ he₂
  let wB := MixedBlock.prob ρ P Q (fun _ w => w ∈ bad)
  have h0 : 0 ≤ wB := prob_nonneg hρ _ _ _
  have hΔ : (1 : ℝ) / 4 ≤ 1 - (D : ℝ) / Fintype.card F := by
    have hq₀ : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    have hq₂ : (2 : ℝ) * D ≤ Fintype.card F := by exact_mod_cast (show 2 * D ≤ _ by omega)
    have hi : (D : ℝ) / Fintype.card F ≤ 1 / 2 := (div_le_iff₀ hq₀).mpr (by linarith)
    linarith
  have hw : wB ≤ 36 * e + 216 * (m + 1 : ℕ) * δ := by
    have hh := (mul_le_mul_of_nonneg_right hΔ h0).trans (hl.trans hu)
    linarith only [hh, hAxis]
  have hbad :
      MixedBlock.prob ρ P Q (fun _ w => ¬IndividualTuple (d := d) hq' w) ≤ wB := by
    refine prob_mono_supported hρ _ _ (fun _ w _ hwn hz => (hb w).mpr ?_)
    have hb : w ∈ tupleCode F I (m + 1) D := not_not.mp (fun h => hwn (hSupport w h))
    by_contra hh
    exact hz ⟨hb, fun ii jj => Nat.le_of_not_gt (fun hi => hh ⟨ii, jj, hi⟩)⟩
  obtain ⟨A', B', hA', hB', hs, hL, hR, hG⟩ :=
    individual_degree_relabel_errors hρ A B P Q hP hQ
      (fun w => ¬IndividualTuple (d := d) hq' w) 0 (not_not.mpr (axis_zero_good hq'))
      hPoint he₁ he₂ (hbad.trans hw)
  exact ⟨A', B', hA', hB', hs, by linarith only [hL], by linarith only [hR], hG⟩

end AxisRestore

end Papers.LowTotalDegree.Tuple
