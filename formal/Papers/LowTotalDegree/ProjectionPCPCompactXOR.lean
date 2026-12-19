module

public import Papers.LowTotalDegree.ProjectionPCPCompactGraph
public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORSoundness
import Mathlib.Tactic

/-! The actual folded XOR and normalized Bell test on the repeated compact
PCP projection game. This theorem concerns the exact mathematical test;
the remaining uniform compact-ticket compiler is separate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactXOR

open Cslib.Logic.PL Cslib.Complexity Matrix QuantumParallelRepetition
open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORNormalize
open BCSHalting.ThreePlayerXORReduction BCSHalting.ThreePlayerXORSoundness
open BCSHalting.ThreePlayerBellThresholds
open ProjectionPCPCompactGame ProjectionPCPCompactGraph ProjectionPCPShortXORInputs
open scoped BigOperators ComplexOrder MatrixOrder

section Generic

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable (G : Game X Y A B) (π : X → Y → A → B) (a₀ : A) (b₀ : B)

local notation "edgeW" => (fun e : X × Y => G.questionWeight (Prod.fst e) (Prod.snd e))
local notation "πE" => (fun e : X × Y => π (Prod.fst e) (Prod.snd e))
local notation "Q" => Displayed (X × Y) a₀ b₀

def coefficient (r : ℝ) (q : Q) : ℝ :=
  foldedWeight (displayed πE a₀ b₀) (originalWeight edgeW r) (discardedSign πE a₀ b₀) q *
    foldedSign (displayed πE a₀ b₀) (originalWeight edgeW r) (discardedSign πE a₀ b₀) q

theorem norm_one (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∑ q, |coefficient G π a₀ b₀ r q| = 1 := by
  have hsum : ∑ e : X × Y, edgeW e = 1 := by
    simpa only [Fintype.sum_prod_type] using G.weight_normalized
  have hZ := (normalization_bounds edgeW πE a₀ b₀ r
    (fun e => G.weight_nonneg e.1 e.2) hsum (by linarith) hr₁).1
  exact folded_bell_l1 (displayed πE a₀ b₀) (originalWeight edgeW r)
    (discardedSign πE a₀ b₀) (hr.trans_le hZ)

def GoodClassical (p ε : ℝ) : Prop :=
  ∃ (a : X → A) (b : Y → B),
    1 - ε ≤ (1 + ∑ q, coefficient G π a₀ b₀ (1 - 2 * p) q *
      localCoordinateCorr a b q) / 2

theorem good_of_policy
    (hg : ∀ x y a b, G.predicate x y a b = true ↔ b = π x y a)
    (p ε : ℝ) (hp : 0 < p) (hpε : p ≤ ε) (hp₁ : p < 1 / 2)
    (h : PerfectPolicy G) :
    GoodClassical G π a₀ b₀ p ε := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, local_coordinate_completeness G π a b a₀ b₀ p ε hp hpε hp₁
    (fun x y hw => ((hg x y (a x) (b y)).mp (h x y hw)).symm)⟩

open Classical in
def GoodQuantum (r η : ℝ) : Prop :=
  ∀ {d₁ d₂ d₃ : Type} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    (ρ : DensityMatrix ((d₁ × d₂) × d₃))
    (U : X → Rep a₀ → Matrix d₁ d₁ ℂ) (V : Y → Rep b₀ → Matrix d₂ d₂ ℂ)
    (W : X → Rep a₀ → Matrix d₃ d₃ ℂ),
    (∀ x f, star (U x f) * U x f ≤ 1) →
    (∀ y f, star (V y f) * V y f ≤ 1) →
    (∀ x f, star (W x f) * W x f ≤ 1) →
    (∀ x f, IsSelfAdjoint (W x f)) →
    |normalizedBias ρ edgeW πE a₀ b₀ r (fun e => U e.1) (fun e => V e.2) (fun e => W e.1)| ≤ η

theorem good_of_gap
    (hg : ∀ x y a b, G.predicate x y a b = true ↔ b = π x y a)
    (r η : ℝ) (hr : 0 < r) (hr₁ : r < 1) (hη : 0 ≤ η)
    (hgap : entangledValue G ≤ (1 - r ^ 2) * η ^ 2) :
    GoodQuantum G π a₀ b₀ r η := by
  classical
  intro d₁ d₂ d₃ _ _ _ ρ U V W hU hV hW hWh
  exact normalized_projection_bias_le ρ G π hg a₀ b₀ r η hr hr₁ hη hgap U V W hU hV hW hWh

end Generic

open ProjectionPCPGap

set_option maxHeartbeats 900000 in
-- The projection has dependent finite supports, shared by all three statements.
open Classical in
theorem folded_compact_promise (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    ∃ (p : ℚ) (t : ℕ), 0 < (p : ℝ) ∧ (p : ℝ) ≤ ε ∧ (p : ℝ) < 1 / 2 ∧ 0 < t ∧
      ∀ (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3),
        let R := (wireGame φ hφ h₃).repeat t
        let P := repeatProject φ hφ h₃ t
        let r := 1 - 2 * (p : ℝ)
        (∑ q, |coefficient R P 0 0 r q|) = 1 ∧
        (φ.Satisfiable → GoodClassical R P 0 0 (p : ℝ) ε) ∧
        (φ ∈ (NonemptyGap (1 - gamma₀)).no → GoodQuantum R P 0 0 r η) := by
  obtain ⟨p, t, hp, hpε, hp₁, ht, hrep⟩ := exists_repeated_promise ε η hε hη h
  refine ⟨p, t, hp, hpε, hp₁, ht, ?_⟩
  intro φ hφ h₃
  let R := (wireGame φ hφ h₃).repeat t
  have h₁ : (0 : ℝ) < 1 - 2 * (p : ℝ) := by linarith
  have h₂ : (1 - 2 * (p : ℝ)) < 1 := by linarith
  have hh := repeated_graph φ hφ h₃ t
  obtain ⟨hyes, hno⟩ := hrep φ hφ h₃
  exact ⟨norm_one R _ 0 0 _ h₁ h₂.le,
    fun hs => good_of_policy R _ 0 0 hh p ε hp hpε hp₁ (hyes hs),
    fun hs => good_of_gap R _ 0 0 hh _ η h₁ h₂ hη.le (hno hs)⟩

end Papers.LowTotalDegree.ProjectionPCPCompactXOR
