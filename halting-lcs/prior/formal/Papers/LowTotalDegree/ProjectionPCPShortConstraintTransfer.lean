module

public import Papers.LowTotalDegree.ProjectionPCPShortVerifier
public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! Constraint errors transfer through the raw bit, using one bipartite
chain per occurrence and one joint experiment for same-name gates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortConstraintTransfer

open Matrix Finset Cslib.Quantum StrategyMatrix
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open scoped BigOperators ComplexOrder Kronecker


variable {ι κ A B C S : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Fintype A] [Fintype B] [Fintype C] [Fintype S]

local notation "D" => (Matrix (ι × κ) (ι × κ) ℂ)

theorem occurrence_chain {ρ : D} (hρ : ρ.PosSemidef)
    (R : POVM A ι) (raw : POVM Bit κ) (P : POVM B ι) (Q : POVM B κ)
    (readR : A → Bit) (read : B → Bit) :
    MixedBlock.prob ρ R Q (fun a v => readR a ≠ read v) ≤ 3 *
      (MixedBlock.prob ρ R raw (fun a b => readR a ≠ b) +
      MixedBlock.prob ρ P raw (fun v b => read v ≠ b) +
      MixedBlock.prob ρ P Q (· ≠ ·)) := by
  have h := chain3 hρ (mapOutcome readR R) (mapOutcome read P)
    (mapOutcome id raw) (mapOutcome read Q)
  simp only [prob_map hρ, id_eq] at h
  have h' : MixedBlock.prob ρ P Q (fun a b => read a ≠ read b) ≤ MixedBlock.prob ρ P Q (· ≠ ·) :=
    prob_mono hρ P Q (fun _ _ hn e => hn (congrArg read e))
  linarith only [h, h']

theorem prob_le_sum {ρ : D} (hρ : ρ.PosSemidef) (L : POVM A ι) (R : POVM B κ)
    (bad : A → B → Prop) (events : S → A → B → Prop) (h : ∀ a b, bad a b → ∃ s, events s a b) :
    MixedBlock.prob ρ L R bad ≤ ∑ s, MixedBlock.prob ρ L R (events s) := by
  classical
  let pair (a : A) (b : B) := ((L.effect a ⊗ₖ R.effect b) * ρ).trace.re
  let value (s : S) (a : A) (b : B) : ℝ := if events s a b then pair a b else 0
  have hv (s a b) : 0 ≤ value s a b := by
    unfold value
    split_ifs
    · exact pair_mass_nonneg hρ L R a b
    · exact le_rfl
  calc
    _ ≤ ∑ a, ∑ b, ∑ s, value s a b := by
      unfold MixedBlock.prob
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      by_cases hab : bad a b
      · obtain ⟨s, hs⟩ := h a b hab
        simpa only [hab, ite_true, value, hs] using
          (single_le_sum (fun t _ => hv t a b) (mem_univ s))
      · simpa only [hab, ite_false] using (sum_nonneg fun s _ => hv s a b)
    _ = _ := by
      change (∑ a, ∑ b, ∑ s, value s a b) = ∑ s, ∑ a, ∑ b, value s a b
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl (fun a _ => sum_comm)

theorem same_name_constraint {ρ : D} (hρ : ρ.PosSemidef) (R : POVM (Fin 4) ι)
    (Q : POVM B κ) (kind : Kind) (bits : B → Fin kind.arity → Bit) :
    MixedBlock.prob ρ R Q (fun _ w => ¬ kind.legal (bits w)) ≤
      ∑ s : Fin kind.arity, MixedBlock.prob ρ R Q (fun a w => kind.read a s ≠ bits w s) := by
  apply prob_le_sum hρ
  intro a w hb
  by_contra! h
  apply hb
  have he : kind.read a = bits w := funext h
  exact he ▸ kind.read_legal a

/-- A tested binary equality returns a single common bit on both slots. -/
theorem equality_answer_bit (a : Fin 4) : Kind.read .equality a 0 = Kind.read .equality a 1 :=
  parityEquality_legal a

end Papers.LowTotalDegree.ProjectionPCPShortConstraintTransfer
