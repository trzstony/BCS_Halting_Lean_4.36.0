module

public import Papers.LowTotalDegree.ProjectionPCPDyadicValue
import Mathlib.Tactic

/-! Apply dyadic replacement to the manuscript's actual rational short
projection verifier, preserving its complete table of visible predicates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortDyadicGame

open Finset QuantumParallelRepetition
open ProjectionPCPFieldSampler ProjectionPCPFieldBitExplicitGame ProjectionPCPShortTables
open ProjectionPCPDyadicGame ProjectionPCPDyadicValue ProjectionPCPShortExplicitPerfect
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
  (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)

local notation "G" => (game basis C read hs hRead sign hk hm hℓ hq)
local notation "Ann" => (AliceName basis C read hs hRead sign)
local notation "Bob" => (BobName basis C read hs hRead sign)

/-- Conditional on the original no-case bound only when proving soundness;
the rounded game and sampler are constructed from the rational game alone. -/
theorem exists_dyadic_projection {c : ℝ} (hc : 0 < c) :
    ∃ b, ∃ D : Rounded G b,
      (∀ x y, 0 < D.game.questionWeight x y ↔ 0 < (G).questionWeight x y) ∧
      (∀ x y (a : Fin 4), ∃! d : Bit, D.game.predicate x y a d = true) ∧
      (∀ a : Ann → Fin 4, ∀ d : Bob → Bit,
        (deterministic D.game a d).winProbability = 1 ↔
          (deterministic G a d).winProbability = 1) ∧
      (entangledValue G ≤ 1 - c → entangledValue D.game ≤ 1 - c / 2) ∧
      (∃ sample : (Fin b → Bool) → Live G, ∀ f : Ann × Bob → ℝ,
        (𝔼 t : Fin b → Bool, f (sample t).val) =
          ∑ x, ∑ y, D.game.questionWeight x y * f (x,y)) := by
  let p (z : Ann × Bob) := wireMass basis C read hs hRead sign z.1 z.2
  have h (z : Ann × Bob) : weight G z = (p z : ℝ) :=
    game_questionWeight basis C read hs hRead sign hk hm hℓ hq z.1 z.2
  obtain ⟨b, D, _, hPerfect, hSound⟩ := exists_for_rational_game p h hc
  refine ⟨b, D, D.game_support_iff, ?_, hPerfect, hSound, D.exists_fair_sampler⟩
  intro x y a
  exact game_projection basis C read hs hRead sign hk hm hℓ hq x y a

end Papers.LowTotalDegree.ProjectionPCPShortDyadicGame
