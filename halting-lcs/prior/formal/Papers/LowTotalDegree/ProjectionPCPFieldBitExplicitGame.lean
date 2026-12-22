module

public import Papers.LowTotalDegree.ProjectionPCPExplicitProjection
public import Papers.LowTotalDegree.ProjectionPCPFieldBitFullNormalize
import Mathlib.Tactic

/-! The actual two-bit/one-bit projection game with deduplicated
visible questions and exact rational weights on its sampled pairs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitGame

open Finset QuantumParallelRepetition ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitGameCoins ProjectionPCPFieldBitFullMass ProjectionPCPFieldBitFullNormalize
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPExplicitProjection
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Widths" => (Width k : Name F m ℓ s → Type)
local notation "AQ" => ProjectionPCPShortVerifier.AliceQuestion Widths
local notation "BQ" => Coordinate Widths

abbrev ActualDraw := Live (shortMass basis C read hs hRead sign)

def actualQuestions (e : ActualDraw basis C read hs hRead sign) : AQ × BQ :=
  shortQuestions basis C read hs hRead sign e.val

def actualWeight (e : ActualDraw basis C read hs hRead sign) : ℚ :=
  shortMass basis C read hs hRead sign e.val

theorem actualWeight_nonneg (e : ActualDraw basis C read hs hRead sign) :
    0 ≤ actualWeight basis C read hs hRead sign e :=
  shortMass_nonneg basis C read hs hRead sign e.val

theorem actualWeight_one (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F) :
    (∑ e : ActualDraw basis C read hs hRead sign,
      actualWeight basis C read hs hRead sign e) = 1 := by
  have h := positive_mass_restrict (shortMass basis C read hs hRead sign)
    (shortMass_nonneg basis C read hs hRead sign) (fun _ => 1)
  simp only [mul_one, ← Rat.cast_sum, shortMass_one basis C read hs hRead sign hk hm hℓ hq,
    Rat.cast_one] at h
  exact_mod_cast h

abbrev AliceName := Left (actualQuestions basis C read hs hRead sign)
abbrev BobName := Right (actualQuestions basis C read hs hRead sign)

def wireMass (x : AliceName basis C read hs hRead sign)
    (y : BobName basis C read hs hRead sign) : ℚ :=
  namedMass (actualQuestions basis C read hs hRead sign)
    (actualWeight basis C read hs hRead sign) x y

def game (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F) :
    Game (AliceName basis C read hs hRead sign) (BobName basis C read hs hRead sign) (Fin 4) Bit :=
  asGame (actualQuestions basis C read hs hRead sign) (actualWeight basis C read hs hRead sign)
    (actualWeight_nonneg basis C read hs hRead sign)
    (actualWeight_one basis C read hs hRead sign hk hm hℓ hq)
    (fun x y a b => decide (projectedBit x y a = b))

theorem game_questionWeight (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)
    (x : AliceName basis C read hs hRead sign) (y : BobName basis C read hs hRead sign) :
    (game basis C read hs hRead sign hk hm hℓ hq).questionWeight x y =
      (wireMass basis C read hs hRead sign x y : ℝ) := rfl

theorem game_projection (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)
    (x : AliceName basis C read hs hRead sign) (y : BobName basis C read hs hRead sign)
    (a : Fin 4) :
    ∃! b : Bit, (game basis C read hs hRead sign hk hm hℓ hq).predicate x y a b = true := by
  refine ⟨projectedBit x.val y.val a, ?_, ?_⟩
  · change decide (projectedBit x.val y.val a = projectedBit x.val y.val a) = true
    exact decide_eq_true rfl
  · intro b h
    change decide (projectedBit x.val y.val a = b) = true at h
    exact (of_decide_eq_true h).symm

theorem game_visibleLaw (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)
    (f : AQ × BQ → ℝ) :
    (∑ x, ∑ y, (game basis C read hs hRead sign hk hm hℓ hq).questionWeight x y *
      f (x.val, y.val)) = shortAverage basis C read hs hRead sign f := by
  change (∑ x, ∑ y, (namedMass (actualQuestions basis C read hs hRead sign)
    (actualWeight basis C read hs hRead sign) x y : ℝ) * f (x.val, y.val)) = _
  rw [namedMass_push]
  change (∑ e : ActualDraw basis C read hs hRead sign,
    (shortMass basis C read hs hRead sign e : ℝ) *
      f (shortQuestions basis C read hs hRead sign e)) = _
  exact (positive_mass_restrict (shortMass basis C read hs hRead sign)
    (shortMass_nonneg basis C read hs hRead sign)
    (fun e => f (shortQuestions basis C read hs hRead sign e))).trans
      (shortAverage_eq_sum basis C read hs hRead sign hk f).symm

end Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitGame

