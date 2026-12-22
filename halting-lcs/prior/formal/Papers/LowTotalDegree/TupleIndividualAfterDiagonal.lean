module

public import Papers.LowTotalDegree.TupleIndividualBudgets
public import Papers.LowTotalDegree.TupleAxisCorrection
import Mathlib.Tactic

/-! The exact individual-degree conclusion from the observed branch losses.
The retained diagonal branch uses the same raw direction labels as the
initial tuple extraction. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling Matrix Cslib.Quantum EndToEnd StrategyMatrix BCSHalting
open scoped ComplexOrder

variable {F I L ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype L] [Nonempty L]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (I → F)
local notation "Word" => (Pt → Sym)
local notation "Axis" => (I → Fin (d + 1) → F)
local notation "D" => ((m + 1) * d)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Once the branch laws are read from the concrete sampler, these are the
three exact same-state comparisons in the simultaneous individual-degree test.
The operator correction has already absorbed all chosen-component/axis
subevents, so there is no outside-mass premise. -/
theorem simultaneous_individual_degree_of_observed_branches
    (hq : 2 * D + 1 ≤ Fintype.card F) {R δ : ℝ} (hR : 1 ≤ R)
    (hcl : EndToEnd.Classical (EndToEnd.code F (m + 1) D) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : Pt → POVM Sym ι) (B : Pt → POVM Sym κ)
    (AxisM : L → Fin (m + 1) → (Fin m → F) → POVM Axis ι)
    (hAxis : ∀ l j y, IsProjPOVM (AxisM l j y)) (hB : ∀ x, IsProjPOVM (B x))
    (DiagM : Finset Pt → Pt → POVM Word ι)
    (hDiag : ∀ s v, v ∈ lineDirs s → ∀ g, ¬Legal (tupleCode F I (m + 1) D) s g →
      (DiagM s v).effect g = 0)
    (reject : Fin (m + 1) × Fin 3 × Fin 3 → ℝ) (hn : ∀ t, 0 ≤ reject t)
    (hd : (∑ t, reject t) / (9 * (m + 1 : ℕ)) ≤ δ)
    (hAxisBranch : ∀ j, avg univ (fun l => avg univ (fun x =>
      MixedBlock.prob ρ (axisEvalPOVM (AxisM l) j x) (B x) (· ≠ ·))) = reject (j, 1, 0))
    (hPtBranch : ∀ j, reject (j, 0, 0) =
      avg univ (fun x => MixedBlock.prob ρ (A x) (B x) (· ≠ ·)))
    (hDiagBranch : labeledLineLoss ρ DiagM B ≤ reject (0, 2, 0)) :
    let K := sharpBlockConstant (6 * R)
    let bound := (756 * K + 252) * (m + 1 : ℕ) * δ
    ∃ GA : POVM Word ι, ∃ GB : POVM Word κ, IsProjPOVM GA ∧ IsProjPOVM GB ∧
      (∀ w, ¬IndividualTuple (d := d) (show D < Fintype.card F by omega) w →
        GA.effect w = 0 ∧ GB.effect w = 0) ∧
      avg univ (fun x => MixedBlock.prob ρ GA (B x) (fun w b => w x ≠ b)) ≤ bound ∧
      avg univ (fun x => MixedBlock.prob ρ (A x) GB (fun a w => a ≠ w x)) ≤ bound ∧
      MixedBlock.prob ρ GA GB (· ≠ ·) ≤ bound := by
  classical
  have hδ₀ : 0 ≤ δ := (div_nonneg (sum_nonneg fun t _ => hn t) (by positivity)).trans hd
  obtain ⟨ha, hp⟩ := individual_axis_point_budgets reject hn δ _ hd hPtBranch
  have hAxisLoss : individualAxisLoss ρ AxisM B ≤ 9 * (m + 1 : ℕ) * δ := by
    simpa only [individualAxisLoss, hAxisBranch] using ha
  obtain ⟨P, Q, hP, hQ, _, hQs, hOne, hBoth, _⟩ := simultaneous_diagonal_total_degree
    (by omega : 1 ≤ m + 1) hq hR hcl hρ hρ1 DiagM B hDiag reject hn hd hDiagBranch
  let K := sharpBlockConstant (6 * R)
  let e := 18 * K * (m + 1 : ℕ) * δ
  have he₁ : avg univ (fun x => MixedBlock.prob ρ P (B x) (fun w b => w x ≠ b)) ≤ e := by
    rw [avg, card_univ, Finset.sum_div]
    exact hOne.trans_eq (by dsimp [K, e]; ring)
  have he₂ : MixedBlock.prob ρ P Q (· ≠ ·) ≤ e := hBoth.trans_eq (by dsimp [K, e]; ring)
  exact individual_degree_axis_correction hρ hq AxisM A B P Q hAxis hB hP hQ hQs hδ₀
    (show e ≤ 18 * K * (m + 1 : ℕ) * δ from le_rfl) hp he₁ he₂ hAxisLoss

end Papers.LowTotalDegree.Tuple
