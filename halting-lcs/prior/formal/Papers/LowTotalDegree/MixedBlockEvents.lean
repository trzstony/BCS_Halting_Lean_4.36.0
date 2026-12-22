module

public import Papers.LowTotalDegree.MixedDensity
public import Papers.LowTotalDegree.MixedPurification
import Mathlib.Tactic

/-! Event bookkeeping for the fixed-space density-matrix form of the block test. -/

@[expose] public section

namespace Papers.LowTotalDegree.MixedBlock

open Matrix Finset Cslib.Quantum StrategyMatrix EndToEnd Comparison FilterIteration
open _root_.Papers.LowTotalDegree.Filter
open scoped ComplexOrder Kronecker

variable {X Sig ι κ e A B : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype e] [Fintype A] [Fintype B]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

open scoped Classical in
/-- The bad-event probability, evaluated on the unchanged density operator. -/
noncomputable def prob (ρ : Density) (M : POVM A ι) (N : POVM B κ)
    (bad : A → B → Prop) : ℝ :=
  ∑ a, ∑ b, if bad a b then ((M.effect a ⊗ₖ N.effect b) * ρ).trace.re else 0

/-- The loss of the original mixed strategy against the actual block law. -/
noncomputable def loss (ρ : Density) (μ : Finset X → ℝ)
    (Alice : Finset X → POVM (X → Sig) ι) (Bob : X → POVM Sig κ) : ℝ :=
  ∑ j : Finset X × X, queryWeight μ j * prob ρ (Alice j.1) (Bob j.2) (fun g a => g j.2 ≠ a)

/-- Projective codeword measurements on the original local spaces, in the three experiments. -/
def ThreeBounds (ρ : Density) (code : Finset (X → Sig)) (μ : Finset X → ℝ)
    (Alice : Finset X → POVM (X → Sig) ι) (Bob : X → POVM Sig κ) (K δ : ℝ) : Prop :=
  ∃ (P : POVM (X → Sig) ι) (Q : POVM (X → Sig) κ),
    IsProjPOVM P ∧ IsProjPOVM Q ∧ (∀ w ∉ code, P.effect w = 0) ∧
    (∀ w ∉ code, Q.effect w = 0) ∧
    ∑ x, prob ρ P (Bob x) (fun w y => w x ≠ y) / Fintype.card X ≤ K * δ ∧
    prob ρ P Q (fun w w' => w ≠ w') ≤ K * δ ∧
    ∑ S, μ S * prob ρ (Alice S) Q (fun g w => ∃ z ∈ S, g z ≠ w z) ≤ K * δ

omit [DecidableEq Sig] in
theorem loss_column {ρ : Density} (hρ : ρ.PosSemidef) (μ : Finset X → ℝ)
    (Alice : Finset X → POVM (X → Sig) ι) (Bob : X → POVM Sig κ) :
    MixedPurification.blockLoss μ (MixedDensity.column hρ) Alice Bob = loss ρ μ Alice Bob := by
  simp only [MixedPurification.blockLoss, MixedDensity.column_event, loss, prob]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype Sig] [DecidableEq Sig] in
/-- The concrete game for a block law; no additional assumption on the game is needed. -/
noncomputable def canonicalGame {μ : Finset X → ℝ} (hμ : IsPairLaw μ) :
    Cslib.PCP.TwoProverGame (Finset X) X (X → Sig) Sig where
  questions := PMF.ofFintype (fun j => ENNReal.ofReal (queryWeight μ j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => query_nonneg hμ j), query_sum hμ,
      ENNReal.ofReal_one])
  accepts _ x g y := g x = y

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype Sig] [DecidableEq Sig] in
theorem canonicalGame_isBlockGame {μ : Finset X → ℝ} (hμ : IsPairLaw μ) :
    IsBlockGame μ (canonicalGame (Sig := Sig) hμ) := by
  constructor
  · intro b x
    dsimp only [canonicalGame]
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (query_nonneg hμ _)]
    simp only [queryWeight, mul_div_assoc]
  · exact fun _ _ _ _ => Iff.rfl

theorem density_predictor {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {code : Finset (X → Sig)} {allowed : Finset X → (X → Sig) → Prop} {μ : Finset X → ℝ}
    {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (game : Cslib.PCP.TwoProverGame (Finset X) X (X → Sig) Sig) (hGame : IsBlockGame μ game)
    (Alice : Finset X → POVM (X → Sig) ι) (Bob : X → POVM Sig κ)
    (hLegal : ∀ b, μ b ≠ 0 → ∀ g, ¬allowed b g → (Alice b).effect g = 0) :
    ∃ Q : POVM {p // p ∈ code} κ,
      (∑ j : Finset X × X, queryWeight μ j *
        prob ρ (Alice j.1) Q (fun g p => g j.2 ≠ p.1 j.2)) ≤
        boostConstant R * loss ρ μ Alice Bob := by
  obtain ⟨Q, hQ⟩ := MixedPurification.predictor h game hGame (MixedDensity.column hρ)
    ((MixedDensity.column_trace hρ).trans hρ1) Alice Bob hLegal
  exact ⟨Q, by simpa only [MixedDensity.column_event, loss_column, prob] using hQ⟩

end Papers.LowTotalDegree.MixedBlock
