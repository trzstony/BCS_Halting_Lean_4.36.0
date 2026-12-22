module

public import Papers.LowTotalDegree.TuplePredictionChain
import Mathlib.Tactic

/-! Compose the polynomial checks into the decoded rejection bound on one fixed
seed, before replacing it by two private seeds. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum DiagonalSampling StrategyMatrix
open BCSHalting.RecoveryDistance (prob_mono prob_map prob_union_le pair_mass_nonneg)
open scoped ComplexOrder Kronecker

variable {G A B X V ι κ : Type} [Fintype G] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Alice's outcome marginal, which does not depend on Bob's question or measurement. -/
noncomputable def leftOutcomeMass (ρ : Density) (P : POVM G ι) (g : G) : ℝ :=
  (((P.effect g ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ).trace).re

open scoped Classical in
theorem left_event_marginal (ρ : Density) (P : POVM G ι) (Q : POVM A κ) (bad : G → Prop) :
    MixedBlock.prob ρ P Q (fun g _ => bad g) =
      ∑ g, if bad g then leftOutcomeMass ρ P g else 0 := by
  classical
  unfold MixedBlock.prob
  refine sum_congr rfl fun g _ => ?_
  by_cases h : bad g
  · simp only [h, ite_true, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul]
    unfold leftOutcomeMass
    have he : ∑ a, P.effect g ⊗ₖ Q.effect a = P.effect g ⊗ₖ (∑ a, Q.effect a) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    rw [he, Q.sum_effect]
  · simp [h]

theorem leftOutcomeMass_nonneg {ρ : Density} (hρ : ρ.PosSemidef)
    (P : POVM G ι) (g : G) : 0 ≤ leftOutcomeMass ρ P g :=
  Comparison.re_trace_mul_nonneg ((P.posSemidef g).kronecker Matrix.PosSemidef.one) hρ

variable [Fintype X] [Fintype V]

open scoped Classical in
/-- If a false polynomial identity fails at half the points, its mass is at most
twice the pointwise identity loss of Bob's submitted answers plus twice the
decoded-versus-original point mismatch. -/
theorem identity_failure_mass {ρ : Density} (hρ : ρ.PosSemidef)
    (P : POVM G ι) (Q : POVM A κ) (N : X → POVM V κ)
    (value : G → X → V) (checkFails : X → V → Prop) (bad : G → Prop)
    (hhalf : ∀ g, bad g →
      (1 : ℝ) / 2 ≤ avg univ (fun x : X => if checkFails x (value g x) then 1 else 0)) :
    MixedBlock.prob ρ P Q (fun g _ => bad g) ≤
      2 * (avg univ (fun x => MixedBlock.prob ρ P (N x) (fun _ b => checkFails x b)) +
        avg univ (fun x => MixedBlock.prob ρ P (N x) (fun g b => value g x ≠ b))) := by
  classical
  have hu (x : X) := prob_union_le hρ P (N x) (bad := fun g _ => checkFails x (value g x))
    (bad₁ := fun _ b => checkFails x b) (bad₂ := fun g b => value g x ≠ b)
    (fun g b hc => by
      by_cases e : value g x = b
      · exact Or.inl (e ▸ hc)
      · exact Or.inr e)
  have hub := avg_mono univ (fun x (_ : x ∈ (univ : Finset X)) => hu x)
  rw [avg_add] at hub
  have hmass :
      MixedBlock.prob ρ P Q (fun g _ => bad g) / 2 ≤
        avg univ (fun x => MixedBlock.prob ρ P (N x) (fun g _ => checkFails x (value g x))) := by
    simp only [left_event_marginal]
    rw [Finset.sum_div]
    have hsum : avg univ (fun x =>
        ∑ g, if checkFails x (value g x) then leftOutcomeMass ρ P g else 0) =
        ∑ g, leftOutcomeMass ρ P g *
          avg univ (fun x => if checkFails x (value g x) then (1 : ℝ) else 0) := by
      calc
        _ = ∑ g, avg univ (fun x =>
            if checkFails x (value g x) then leftOutcomeMass ρ P g else 0) := by
          simp only [avg, ← sum_div]
          congr 1
          exact Finset.sum_comm
        _ = _ := by
          refine sum_congr rfl fun g _ => ?_
          rw [← avg_scale]
          refine congrArg (avg (univ : Finset X)) (funext fun x => ?_)
          split_ifs <;> simp
    rw [hsum]
    refine sum_le_sum fun g _ => ?_
    by_cases hg : bad g
    · rw [ite_eq_left hg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hhalf g hg)
        (leftOutcomeMass_nonneg hρ P g)
    · exact by
        simp only [hg, ite_false, zero_div]
        refine mul_nonneg (leftOutcomeMass_nonneg hρ P g) (avg_nonneg _ fun x _ => ?_)
        split <;> norm_num
  linarith

open scoped Classical in
/-- The same-seed decoded answer experiment rejects only upon tuple disagreement
or one of the two polynomial certificate failures. -/
theorem decoded_rejection_le {ρ : Density} (hρ : ρ.PosSemidef)
    (P : POVM G ι) (Q : POVM G κ)
    (decode₁ : G → A) (decode₂ : G → B) (reject : A → B → Prop)
    (badIdentity badOutside : G → Prop)
    (hAccept : ∀ g, ¬badIdentity g → ¬badOutside g → ¬reject (decode₁ g) (decode₂ g)) :
    MixedBlock.prob ρ (mapOutcome decode₁ P) (mapOutcome decode₂ Q) reject ≤
      MixedBlock.prob ρ P Q (· ≠ ·) +
        MixedBlock.prob ρ P Q (fun a _ => badIdentity a) +
        MixedBlock.prob ρ P Q (fun _ b => badOutside b) := by
  classical
  rw [prob_map hρ P Q]
  have h₁ := prob_union_le hρ P Q
    (bad := fun a b => reject (decode₁ a) (decode₂ b))
    (bad₁ := fun a b => a ≠ b ∨ badIdentity a) (bad₂ := fun _ b => badOutside b)
    (fun a b h => by
      by_cases e : a = b
      · subst b
        by_cases he : badIdentity a
        · exact Or.inl (Or.inr he)
        · by_cases hu : badOutside a
          · exact Or.inr hu
          · exact (hAccept _ he hu h).elim
      · exact Or.inl (Or.inl e))
  exact h₁.trans (add_le_add
    (prob_union_le hρ P Q (bad := fun a b => a ≠ b ∨ badIdentity a)
      (bad₁ := (· ≠ ·)) (bad₂ := fun a _ => badIdentity a) (fun _ _ h => h)) le_rfl)

open scoped Classical in
/-- Compose the three checked failure masses into the manuscript's `γ`.
The last input is precisely the sum of the five prediction mismatch charges
divided by the common field gap. -/
theorem fixed_seed_decoded_gamma {ρ : Density} (hρ : ρ.PosSemidef)
    (P : POVM G ι) (Q : POVM G κ)
    (decode₁ : G → A) (decode₂ : G → B) (reject : A → B → Prop)
    (badIdentity badOutside : G → Prop)
    (hAccept : ∀ g, ¬badIdentity g → ¬badOutside g → ¬reject (decode₁ g) (decode₂ g))
    {e A' idLoss Δ : ℝ}
    (hAgree : MixedBlock.prob ρ P Q (· ≠ ·) ≤ e)
    (hId : MixedBlock.prob ρ P Q (fun a _ => badIdentity a) ≤ 2 * (idLoss + e))
    (hOutside : MixedBlock.prob ρ P Q (fun _ b => badOutside b) ≤ (30 * e + 3 * A') / Δ) :
    MixedBlock.prob ρ (mapOutcome decode₁ P) (mapOutcome decode₂ Q) reject ≤
      2 * idLoss + 3 * e + (30 * e + 3 * A') / Δ := by
  linarith [decoded_rejection_le hρ P Q decode₁ decode₂ reject badIdentity badOutside hAccept]

end Papers.LowTotalDegree.Tuple
