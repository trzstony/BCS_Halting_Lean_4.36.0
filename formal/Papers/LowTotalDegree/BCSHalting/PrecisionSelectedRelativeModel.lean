module
public import Papers.LowTotalDegree.BCSHalting.CenterSelectedLocalCommutant
public import Papers.LowTotalDegree.BCSHalting.PrecisionHExactNormalization
import Mathlib.Tactic

/-! The exact germ normalizer consumes the same fixed H polar tuple
used in the selected local energy inequalities. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRelativeModel

open Turing Filter Matrix
open MatrixMachineWitness PrecisionFiniteCompiler PrecisionCountersequence
open PrecisionSelectedKills PrecisionKilledComponent PrecisionHRootConjugation
open PrecisionHNormalization
open PrecisionHSelected
open CenterSignRounding CornerWordTransport CenterRankClassAlgebra CenterRankExpectation
open BlockDiagonalGap
open TracialMatrixQuotient CenterSelectedLocalCommutant CornerExpectationCoordinates
open scoped Matrix.Norms.Frobenius ComplexOrder Topology BigOperators

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a l A s)
variable (H : ∀ i, HGen n → CornerUnitary (cut a l A s C i))

variable (n₀ r₀ : ∀ i, J i → ℕ) [∀ i j, NeZero (r₀ i j)]
variable (T₀ : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n₀ i j) × Fin (r₀ i j))
  (Σ j : J i, Fin (n₀ i j) × Fin (r₀ i j)) ℂ ≃⋆ₐ[ℂ]
    Matrix (Fin (N a i)) (Fin (N a i)) ℂ)

def Near (c : ℝ) (ρ : ℕ → ℝ) : Prop :=
  ∀ᶠ i in l, ∀ X : LocalContraction (cut a l A s C i),
    ‖X.val - ambient (n₀ i) (r₀ i) (T₀ i) X.val‖ ^ 2 / (cut a l A s C i).trace.re ≤
      c * ((∑ j, ‖(H i j).val * X.val - X.val * (H i j).val‖ ^ 2) /
        (cut a l A s C i).trace.re) + ρ i

def Rev (ρ : ℕ → ℝ) : Prop :=
  ∀ᶠ i in l, ∀ X : LocalContraction (cut a l A s C i),
    ambient (n₀ i) (r₀ i) (T₀ i) X.val = X.val →
    (∑ j, ‖(H i j).val * X.val - X.val * (H i j).val‖ ^ 2) /
        (cut a l A s C i).trace.re ≤ ρ i

set_option maxHeartbeats 1000000 in
-- Both coordinates and polar H operators are definitionally the ones in the chosen component.
omit [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] in
theorem mem_commutant_iff_supported
    (hQ : ∀ i, cut a l A s C i ∈ rankAlgebra (n₀ i) (r₀ i) (T₀ i))
    (c : ℝ) (ρ : ℕ → ℝ) (hr : Tendsto ρ l (𝓝 0))
    (hn : Near a l A s C H n₀ r₀ T₀ c ρ) (hv : Rev a l A s C H n₀ r₀ T₀ ρ)
    (x : PrecisionHNormalization.CornerRing a l A s C) :
    x ∈ commutant a l A s C H ↔
      ∃ X : BSeq (PrecisionHRootConjugation.dims a l A s C),
        (∀ i, up (C.coords i) (X.val i) ∈ rankAlgebra (n₀ i) (r₀ i) (T₀ i)) ∧
          q _ l X = x := by
  have he : x ∈ commutant a l A s C H ↔ ∀ j, Commute (Himage a l A s C H j) x := by
    rw [commutant, Subring.mem_centralizer_iff]
    exact ⟨fun hh j => hh _ ⟨j, rfl⟩, fun hh y ⟨j, hj⟩ => hj ▸ hh j⟩
  rw [he]
  exact exact_relative_commutant (S := HGen n) _ C.coords n₀ r₀ T₀ H hQ l c ρ hr hn hv x

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRelativeModel
