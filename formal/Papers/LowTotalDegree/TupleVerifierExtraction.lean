module

public import Papers.LowTotalDegree.TupleVerifierBudgets
public import Papers.LowTotalDegree.RevisedTensor.LineLabels
import Mathlib.Tactic

/-! Apply the exact tuple theorem to the concrete verifier's raw coefficient
line answers. The output labels are the unique bounded polynomials represented
by the supported evaluation words. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix MvPolynomial EndToEnd StrategyMatrix DiagonalSampling Cslib.Quantum
open scoped ComplexOrder

variable {F U X Y ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype U]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {h d s : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)
local notation "Word" => (Pt → Sym)
local notation "Poly" => MvPolynomial (Fin h) F
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Exactly one degree-bounded polynomial is represented by each component
of a legal tuple word. Unsupported words may be mapped to zero. -/
noncomputable def tuplePolynomialLabel (hq : d < Fintype.card F)
    (w : Word) (i : AnswerIndex h) : Poly := by
  classical
  exact if hw : w ∈ tupleCode F (AnswerIndex h) h d then
    (RevisedTensor.code_label_unique hq ⟨_, (mem_tupleCode w).mp hw i⟩).exists.choose
  else 0

theorem tuplePolynomialLabel_degree (hq : d < Fintype.card F) (w : Word) (i : AnswerIndex h) :
    (tuplePolynomialLabel hq w i).totalDegree ≤ d := by
  classical
  by_cases h : w ∈ tupleCode F (AnswerIndex h) h d
  · simp only [tuplePolynomialLabel, dite_eq_left h]
    exact (RevisedTensor.code_label_unique hq ⟨_, (mem_tupleCode w).mp h i⟩).exists.choose_spec.1
  · simp [tuplePolynomialLabel, h]

theorem tuplePolynomialLabel_eval (hq : d < Fintype.card F) (w : Word)
    (hw : w ∈ tupleCode F (AnswerIndex h) h d) (i : AnswerIndex h) (z : Pt) :
    eval z (tuplePolynomialLabel hq w i) = w z i := by
  classical
  rw [tuplePolynomialLabel, dite_eq_left hw]
  have he := (RevisedTensor.code_label_unique hq
    ⟨_, (mem_tupleCode w).mp hw i⟩).exists.choose_spec.2 z
  exact he.symm

/-- The raw verifier line and point questions now feed directly into the sharp
tuple block theorem, with no assumption about their being a geometric sampler. -/
theorem actual_verifier_extraction (hh : 1 ≤ h) (hq : 2 * d + 1 ≤ Fintype.card F)
    {R : ℝ} (hR : 1 ≤ R)
    (hc : EndToEnd.Classical (EndToEnd.code F h d) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (L : FiveLayout (Fin h)) (G : U → CircuitCheck (Fin h) s) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι) (B : U → Pt → POVM Sym κ) :
    let ε := 16 * BCSHalting.sharpBlockConstant (6 * R) * fiveVerifierReject ρ L G L₁ L₂ M B
    ∃ (P : U → POVM Word ι) (Q : U → POVM Word κ),
      (∀ u, IsProjPOVM (P u)) ∧ (∀ u, IsProjPOVM (Q u)) ∧
      (∀ u g, g ∉ tupleCode F (AnswerIndex h) h d → (P u).effect g = 0) ∧
      (∀ u g, g ∉ tupleCode F (AnswerIndex h) h d → (Q u).effect g = 0) ∧
      avg univ (fun u => avg univ (fun z =>
        MixedBlock.prob ρ (P u) (B u z) (fun g b => g z ≠ b))) ≤ ε ∧
      avg univ (fun u => MixedBlock.prob ρ (P u) (Q u) (· ≠ ·)) ≤ ε := by
  have he (f : U → ℝ) : (∑ u, ((Fintype.card U : ℝ)⁻¹ * f u)) = avg univ f := by
    rw [← mul_sum]
    simp only [avg, card_univ, div_eq_mul_inv, mul_comm]
  have hline := verifierLineLoss_le_branch hρ L G L₁ L₂ M B
  obtain ⟨P, Q, hP, hQ, hp, hq', h₁, h₂, _⟩ := five_prediction_line_extraction hh hq hR hc hρ hρ1
    (fun _ : U => (Fintype.card U : ℝ)⁻¹) (by intro; positivity)
    (verifierLinePOVM L M) B (verifierLinePOVM_legal L M)
    (fiveBranchReject_nonneg hρ L G L₁ L₂ M B) le_rfl (by simpa only [he] using hline)
  rw [he] at h₁ h₂
  have hfold (u : U) : avg univ (fun z =>
      MixedBlock.prob ρ (P u) (B u z) (fun g b => g z ≠ b)) =
      ∑ z, MixedBlock.prob ρ (P u) (B u z) (fun g b => g z ≠ b) / Fintype.card Pt := by
    rw [avg, card_univ, Finset.sum_div]
  exact ⟨P, Q, hP, hQ, hp, hq', by simpa only [hfold, fiveVerifierReject] using h₁,
    by simpa only [fiveVerifierReject] using h₂⟩

end Papers.LowTotalDegree.Tuple
