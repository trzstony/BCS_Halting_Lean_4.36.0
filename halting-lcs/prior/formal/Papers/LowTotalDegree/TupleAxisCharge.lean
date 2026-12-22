module

public import Papers.LowTotalDegree.TupleAxisModel
public import Papers.LowTotalDegree.TupleAxisMass
import Mathlib.Tactic

/-! A bad tuple chooses one offending coordinate and one component, and is
charged only at that coordinate. The physical axis answers retain their full
tuple outputs. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling MvPolynomial Matrix Cslib.Quantum EndToEnd StrategyMatrix
open BCSHalting.RecoveryDistance (prob_map)
open scoped ComplexOrder Kronecker

variable {F I ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d D : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (I → F)
local notation "Word" => (Pt → Sym)
local notation "Axis" => (I → Fin (d + 1) → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Evaluate the actual Alice axis-answers at the hidden point on the line. -/
noncomputable def axisEvalPOVM
    (M : Fin (m + 1) → (Fin m → F) → POVM Axis ι) (j : Fin (m + 1)) (x : Pt) :
    POVM Sym ι :=
  mapOutcome (fun a i => eval (x ∘ axisSplitEquiv j ∘ Sum.inl) (axisPolynomial (a i)))
    (M j (x ∘ axisSplitEquiv j ∘ Sum.inr))

/-- The averaged axis mismatch accounts for the bad tuple's Bob marginal.
The selected direction and the selected component depend only on the decoded
word, not on the sampling point or on Alice's answer. -/
theorem actual_axis_bad_mass_lower {ρ : Density} (hρ : ρ.PosSemidef)
    (M : Fin (m + 1) → (Fin m → F) → POVM Axis ι) (Q : POVM Word κ)
    (P : POVM Word ι) (hq : D < Fintype.card F)
    (hQ : ∀ w, w ∉ tupleCode F I (m + 1) D → Q.effect w = 0)
    (bad : Finset Word) (i : Word → I) (j : Word → Fin (m + 1))
    (hOff : ∀ w ∈ bad, d < (axisTupleLabel hq w (i w)).degreeOf (j w)) :
    (1 - (D : ℝ) / Fintype.card F) * MixedBlock.prob ρ P Q (fun _ w => w ∈ bad) ≤
      ∑ k : Fin (m + 1), avg univ (fun x =>
        MixedBlock.prob ρ (axisEvalPOVM M k x) Q (fun a w => w ∈ bad ∧ j w = k ∧ a ≠ w x)) := by
  classical
  let p (w : Word) := axisTupleLabel hq w (i w)
  let μ (w : Word) := (((1 : Matrix ι ι ℂ) ⊗ₖ Q.effect w) * ρ).trace.re
  let b (k : Fin (m + 1)) : Finset Word := bad.filter (fun w => j w = k)
  have hPartition : ∑ w ∈ bad, μ w = ∑ k, ∑ w ∈ b k, μ w := by
    simp only [b, sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w _ => ?_
    simp
  have hMarg : MixedBlock.prob ρ P Q (fun _ w => w ∈ bad) = ∑ w ∈ bad, μ w := by
    rw [right_mass, show univ.filter (fun w : Word => w ∈ bad) = bad from
      Finset.ext (fun w => by simp)]
  rw [hMarg, hPartition, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hs := actual_bad_axis_mass hρ (axisSplitEquiv k) (M k) Q p
    (fun w => axisTupleLabel_degree hq w (i w)) (fun w _ a => axisPolynomial (a (i w)))
    (fun w _ a => axisPolynomial_degree (a (i w))) (b k) (fun w hw => by
      rw [axisSplitEquiv_hidden, ← (mem_filter.mp hw).2]
      exact hOff w (mem_filter.mp hw).1)
  apply hs.trans
  refine avg_mono univ fun x _ => ?_
  let f (a : Axis) (i : I) :=
    eval (x ∘ axisSplitEquiv k ∘ Sum.inl) (axisPolynomial (a i))
  have he := prob_map hρ (M k (x ∘ axisSplitEquiv k ∘ Sum.inr)) Q f id
    (fun (a : Sym) w => w ∈ bad ∧ j w = k ∧ a ≠ w x)
  rw [mapOutcome_id] at he
  rw [show axisEvalPOVM M k x = mapOutcome f (M k (x ∘ axisSplitEquiv k ∘ Sum.inr)) from rfl, he]
  refine prob_mono_supported hρ _ _ (fun a w _ hw hh => ?_)
  obtain ⟨hbad, hn⟩ := hh
  obtain ⟨hb, hj⟩ := mem_filter.mp hbad
  refine ⟨hb, hj, fun hh => hn ?_⟩
  rw [axisTupleLabel_eval hq w (not_not.mp fun h => hw (hQ w h))]
  exact (congrFun hh (i w)).symm

end Papers.LowTotalDegree.Tuple
