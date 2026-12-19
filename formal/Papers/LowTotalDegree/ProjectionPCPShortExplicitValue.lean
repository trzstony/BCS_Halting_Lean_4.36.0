module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitGame
public import Papers.LowTotalDegree.ProjectionPCPShortFiniteAdapter
import Mathlib.Tactic

/-! Each finite strategy preserves measured rejection when extended to the
raw question types of the actual short verifier. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortExplicitValue

open ProjectionPCPShortTables ProjectionPCPShortStrategy ProjectionPCPShortFiniteAdapter
open ProjectionPCPShortVerifier
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitFullMass
open ProjectionPCPFieldBitExplicitGame ProjectionPCPExplicitProjection ProjectionPCPShortGameLaw

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (linRead : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : linRead 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
  (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)

local notation "I" => (Width k : Name F m ℓ s → Type)
local notation "G" => (game basis C linRead hs hRead sign hk hm hℓ hq)
local notation "Q" => (actualQuestions basis C linRead hs hRead sign)

set_option maxHeartbeats 500000 in
-- The game passes through two layers of exact finite-support subtypes.
def extended (T : QuantumParallelRepetition.Strategy G) : Strategy I T.Alice T.Bob :=
  extendFinite («I» := I) (l := leftSet Q) (r := rightSet Q) («G» := G) T

set_option maxHeartbeats 750000 in
-- Expose the finite alphabet only at its exact visible-law lemma.
theorem exact_visible_loss (T : QuantumParallelRepetition.Strategy G) :
    shortAverage basis C linRead hs hRead sign
      (visibleError (extended basis C linRead hs hRead sign hk hm hℓ hq T)) =
      1 - T.winProbability := by
  rw [← game_visibleLaw basis C linRead hs hRead sign hk hm hℓ hq]
  exact finite_score_eq («I» := I) (l := leftSet Q) (r := rightSet Q) («G» := G) T
    (by
      intro x y a b
      change decide (projectedBit x.val y.val a = b) = true ↔ _
      exact ⟨of_decide_eq_true, decide_eq_true⟩)

end Papers.LowTotalDegree.ProjectionPCPShortExplicitValue
