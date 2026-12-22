module

public import Papers.LowTotalDegree.TuplePredictionChain
public import Papers.LowTotalDegree.TupleVerifierMass
import Mathlib.Tactic

/-! Once the offending-axis argument controls Bob's bad mass, relabeling the
decoded tuple on both sides preserves projectivity and gives the three claimed
same-state errors. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd StrategyMatrix DiagonalSampling
open BCSHalting.RecoveryDistance (prob_mono prob_map prob_union_le chain3)
open scoped ComplexOrder

variable {X S ι κ : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "W" => (X → S)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Map all offending codewords to the same legal word and compare the three
experiments. The bad-mass input is exactly the estimate from the axis step. -/
theorem individual_degree_relabel {ρ : Density} (hρ : ρ.PosSemidef)
    (A : X → POVM S ι) (B : X → POVM S κ) (P : POVM W ι) (Q : POVM W κ)
    (hP : IsProjPOVM P) (hQ : IsProjPOVM Q) (bad : W → Prop) (zero : W) (hz : ¬bad zero)
    {ε δ w : ℝ} (hm : ℝ) (hm₁ : 1 ≤ hm) (hδ : 0 ≤ δ) (he₀ : 0 ≤ ε)
    (hPoint : avg univ (fun x => MixedBlock.prob ρ (A x) (B x) (· ≠ ·)) ≤ 9 * δ)
    (hOne : avg univ (fun x => MixedBlock.prob ρ P (B x) (fun g b => g x ≠ b)) ≤ ε)
    (hBoth : MixedBlock.prob ρ P Q (· ≠ ·) ≤ ε)
    (hBad : MixedBlock.prob ρ P Q (fun _ g => bad g) ≤ w) (hw : w ≤ 36 * ε + 216 * hm * δ)
    {K : ℝ} (he : ε ≤ 18 * K * hm * δ) :
    ∃ GA : POVM W ι, ∃ GB : POVM W κ, IsProjPOVM GA ∧ IsProjPOVM GB ∧
      (∀ g, bad g → GA.effect g = 0 ∧ GB.effect g = 0) ∧
      avg univ (fun x => MixedBlock.prob ρ GA (B x) (fun g b => g x ≠ b)) ≤
        (756 * K + 252) * hm * δ ∧
      avg univ (fun x => MixedBlock.prob ρ (A x) GB (fun a g => a ≠ g x)) ≤
        (756 * K + 252) * hm * δ ∧
      MixedBlock.prob ρ GA GB (· ≠ ·) ≤ (756 * K + 252) * hm * δ := by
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
  have hK : 0 ≤ K * hm * δ := by linarith only [he₀, he]
  have hδM : δ ≤ hm * δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm₁ hδ
  have hdM : 0 ≤ hm * δ := hδ.trans hδM
  refine ⟨GA, GB, mapOutcome_isProj _ _ hP, mapOutcome_isProj _ _ hQ, ?_, ?_, ?_, ?_⟩
  · intro g hg
    constructor <;> simp [GA, GB, hsup _ hg]
  · have hb := avg_mono univ (fun x (_ : x ∈ (univ : Finset X)) => hLeft x)
    simp only [avg_add, avg_const (univ_nonempty : (univ : Finset X).Nonempty)] at hb
    nlinarith only [hb, hOne, hBadA, hw, he, hK, hdM]
  · have hb := avg_mono univ (fun x (_ : x ∈ (univ : Finset X)) => (hRight x).trans
      (add_le_add (hAg x) le_rfl))
    simp only [avg_add, avg_scale, avg_const (univ_nonempty : (univ : Finset X).Nonempty)] at hb
    nlinarith only [hb, hBoth, hOne, hPoint, hBad, hw, he, hδM, hdM]
  · nlinarith only [hga, he, hK, hdM]

end Papers.LowTotalDegree.Tuple
