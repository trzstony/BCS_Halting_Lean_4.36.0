module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitGame
public import Papers.LowTotalDegree.ProjectionPCPShortFieldPerfect
import Mathlib.Tactic

/-! A single deterministic honest reply table wins the actual finite short projection game. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortExplicitPerfect

open Matrix Finset QuantumParallelRepetition
open ProjectionPCPFieldSampler ProjectionPCPFieldFromFormula ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitGameCoins ProjectionPCPFieldBitLaw
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortPerfect
open ProjectionPCPShortOccurrence
open ProjectionPCPFieldBitExplicitGame ProjectionPCPExplicitProjection
open scoped BigOperators ComplexOrder Kronecker

section Deterministic

variable {A B Y Z : Type} [Fintype A] [Fintype B] [Fintype Y] [Fintype Z]

open Classical in
def unitPOVM {A : Type} [Fintype A] (a : A) : QuantumParallelRepetition.POVM A Unit where
  effect x := if x = a then 1 else 0
  positive x := by
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  complete := by simp

def deterministic (G : Game Y Z A B) (a : Y → A) (b : Z → B) : Strategy G where
  Alice := Unit
  Bob := Unit
  state := ⟨1, Matrix.PosSemidef.one, by rw [Matrix.trace_one, Fintype.card_prod]; norm_num⟩
  aliceMeasurement x := unitPOVM (a x)
  bobMeasurement y := unitPOVM (b y)

theorem local_deterministic (G : Game Y Z A B) (a : Y → A) (b : Z → B) (x : Y) (y : Z)
    (h : G.predicate x y (a x) (b y) = true) :
    (∑ u : A, ∑ v : B, if G.predicate x y u v = true then
      (deterministic G a b).outcomeProbability x y u v else 0) = 1 := by
  classical
  have oneScore : (deterministic G a b).outcomeProbability x y (a x) (b y) = 1 := by
    simp only [Strategy.outcomeProbability, Strategy.jointEffect, deterministic, unitPOVM,
      ite_true, Matrix.one_kronecker_one]
    change ((1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) * 1).trace.re = 1
    rw [Matrix.one_mul, Matrix.trace_one, Fintype.card_prod]
    norm_num
  have zeroScore (u : A) (v : B) (hz : u ≠ a x ∨ v ≠ b y) :
      (deterministic G a b).outcomeProbability x y u v = 0 := by
    rcases hz with hu | hv
    · simp only [Strategy.outcomeProbability, Strategy.jointEffect, deterministic, unitPOVM,
        ite_eq_right hu, Matrix.zero_kronecker]
      change ((1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) * 0).trace.re = 0
      rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    · simp only [Strategy.outcomeProbability, Strategy.jointEffect, deterministic, unitPOVM,
        ite_eq_right hv, Matrix.kronecker_zero]
      change ((1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) * 0).trace.re = 0
      rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  rw [sum_eq_single (a x)]
  · rw [sum_eq_single (b y)]
    · simp only [h, ite_true, oneScore]
    · intro v _ hv
      simp only [zeroScore _ _ (Or.inr hv), ite_self]
    · simp
  · intro u _ hu
    simp only [zeroScore _ _ (Or.inl hu), ite_self, sum_const_zero]
  · simp

end Deterministic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
  (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)

local notation "I" => (Width k : Name F m ℓ s → Type)
local notation "G" => game basis C read hs hRead sign hk hm hℓ hq

private theorem legal_coin (v : ∀ i, I i → Bit)
    (he : ∀ r u, honestLegal v (.tested (equalityConstraint basis C r u)))
    (hc : ∀ r a b, clausePair basis C read hs hRead sign r = some (a, b) →
      honestLegal v (.tested a) ∧ honestLegal v (.tested b))
    (e : Coin C s k) : honestLegal v (.tested (coinRow basis C read hs hRead sign e)) := by
  obtain ⟨r, u, tag⟩ := e
  cases hp : clausePair basis C read hs hRead sign r with
  | none =>
    simpa only [coinRow, hp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using he r u
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have h := hc r a b hp
    fin_cases tag
    · simp only [coinRow, hp]
      change honestLegal v (.tested (equalityConstraint basis C r u))
      exact he r u
    · simp only [coinRow, hp]
      change honestLegal v (.tested (equalityConstraint basis C r u))
      exact he r u
    · simp only [coinRow, hp]
      change honestLegal v (.tested a)
      exact h.1
    · simp only [coinRow, hp]
      change honestLegal v (.tested b)
      exact h.2

private theorem accepts_actual (v : ∀ i, I i → Bit)
    (he : ∀ r u, honestLegal v (.tested (equalityConstraint basis C r u)))
    (hc : ∀ r a b, clausePair basis C read hs hRead sign r = some (a, b) →
      honestLegal v (.tested a) ∧ honestLegal v (.tested b))
    (e : ShortCoin basis C read hs hRead sign) :
    let xy := shortQuestions basis C read hs hRead sign e
    projectedBit xy.1 xy.2 (alice v xy.1) = bit v xy.2 := by
  rcases e with a | a | a
  · exact honest_projection v (.uniform (endpoint C a.1 a.2.1) a.2.2.1) trivial a.2.2.2
  · let o := observedOccurrence basis C read hs hRead sign a.1
    exact honest_projection v (.repair o.1 (chosenPair o.2 a.2.1)) trivial a.2.2
  · exact honest_projection v _ (legal_coin basis C read hs hRead sign v he hc a.1) a.2

/-- Perfect completeness on the exact rational finite wire, using one honest
answer per visible question and no access to the hidden draw or slot. -/
theorem perfect_explicit_tables
    (h : ProjectionPCPFieldFromFormula.Perfect C s
      (ProjectionPCPFieldBitClauses.readBit read) sign) :
    ∃ (a : AliceName basis C read hs hRead sign → Fin 4)
      (b : BobName basis C read hs hRead sign → Bit),
      (deterministic G a b).winProbability = 1 := by
  obtain ⟨v, he, hc⟩ :=
    ProjectionPCPShortFieldPerfect.honest_short_words basis C read sign hs hRead h
  let a (x : AliceName basis C read hs hRead sign) := alice v x.val
  let b (y : BobName basis C read hs hRead sign) := bit v y.val
  let D := actualQuestions basis C read hs hRead sign
  let W := actualWeight basis C read hs hRead sign
  refine ⟨a, b, ?_⟩
  unfold Strategy.winProbability
  change (∑ x, ∑ y, (namedMass D W x y : ℝ) * _) = 1
  rw [namedMass_push]
  have hl (e : ActualDraw basis C read hs hRead sign) :
      (G).predicate (packed D e).1 (packed D e).2 (a (packed D e).1) (b (packed D e).2) = true := by
    exact decide_eq_true (accepts_actual basis C read hs hRead sign v he hc e.val)
  simp only [local_deterministic G a b _ _ (hl _), mul_one, ← Rat.cast_sum]
  exact_mod_cast actualWeight_one basis C read hs hRead sign hk hm hℓ hq

theorem perfect_explicit_game
    (h : ProjectionPCPFieldFromFormula.Perfect C s
      (ProjectionPCPFieldBitClauses.readBit read) sign) :
    ∃ S : Strategy G, S.winProbability = 1 := by
  obtain ⟨a, b, hWin⟩ := perfect_explicit_tables basis C read hs hRead sign hk hm hℓ hq h
  exact ⟨deterministic G a b, hWin⟩

end Papers.LowTotalDegree.ProjectionPCPShortExplicitPerfect
