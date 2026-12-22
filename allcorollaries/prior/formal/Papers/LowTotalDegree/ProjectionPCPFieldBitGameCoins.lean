module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitCoinMass
public import Papers.LowTotalDegree.ProjectionPCPShortOccurrence
import Mathlib.Tactic

/-! Exact finite hidden data of all three short-verifier branches. Visible
questions are obtained only by projecting this data to manuscript names
and coordinates; no private selected slot is exposed to Alice. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitGameCoins

open Finset ProjectionPCPFieldSampler
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDrawMass
open ProjectionPCPFieldBitLaw ProjectionPCPFieldBitCoinMass
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortOccurrence
open BCSHalting RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Widths" => (Width k : Name F m ℓ s → Type)
local notation "AQ" => ProjectionPCPShortVerifier.AliceQuestion Widths
local notation "BQ" => Coordinate Widths

def endpoint (r : Draw F m ℓ s) (i : Fin 2) : Name F m ℓ s :=
  if i = 0 then left C r else right C r

abbrev UniformCoin (C : Config F m ℓ q) (s k : ℕ) :=
  (r : Draw F m ℓ s) × ((i : Fin 2) × (OrderedPair (Width k (endpoint C r i)) Bit × Fin 3))

def observedOccurrence (a : OccurrenceCoin basis C read hs hRead sign) : BQ :=
  (coinRow basis C read hs hRead sign a.1).position a.2

abbrev RepairCoin :=
  (a : OccurrenceCoin basis C read hs hRead sign) ×
    (Partner (observedOccurrence basis C read hs hRead sign a).2 × Fin 3)

abbrev ShortCoin :=
  UniformCoin C s k ⊕
    (RepairCoin basis C read hs hRead sign ⊕ OccurrenceCoin basis C read hs hRead sign)

def uniformQuestions (a : UniformCoin C s k) : AQ × BQ :=
  let i := endpoint C a.1 a.2.1
  let p := a.2.2.1
  (.uniform i p, ⟨i, entry p a.2.2.2⟩)

def repairQuestions (a : RepairCoin basis C read hs hRead sign) : AQ × BQ :=
  let p := observedOccurrence basis C read hs hRead sign a.1
  let l := chosenPair p.2 a.2.1
  (.repair p.1 l, ⟨p.1, entry l a.2.2⟩)

def testedQuestions (a : OccurrenceCoin basis C read hs hRead sign) : AQ × BQ :=
  (.tested (coinRow basis C read hs hRead sign a.1),
    observedOccurrence basis C read hs hRead sign a)

def shortQuestions : ShortCoin basis C read hs hRead sign → AQ × BQ
  | .inl a => uniformQuestions C a
  | .inr (.inl a) => repairQuestions basis C read hs hRead sign a
  | .inr (.inr a) => testedQuestions basis C read hs hRead sign a

def shortMass : ShortCoin basis C read hs hRead sign → ℚ
  | .inl a => drawMass C a.1 / 3 / 2 /
      Fintype.card (OrderedPair (Width k (endpoint C a.1 a.2.1)) Bit) / 3
  | .inr (.inl a) => occurrenceMass basis C read hs hRead sign a.1 / 3 /
      Fintype.card (Partner (observedOccurrence basis C read hs hRead sign a.1).2) / 3
  | .inr (.inr a) => occurrenceMass basis C read hs hRead sign a / 3

omit [Algebra Bit F] in
theorem uniform_question_projects (a : UniformCoin C s k) (answer : Fin 4) (b : Bit) :
    projectedBit (uniformQuestions C a).1 (uniformQuestions C a).2 answer = b ↔
      evenTriple answer a.2.2.2 = b :=
  sampled_acceptance _ _ _ _

theorem repair_question_projects (a : RepairCoin basis C read hs hRead sign)
    (answer : Fin 4) (b : Bit) :
    projectedBit (repairQuestions basis C read hs hRead sign a).1
      (repairQuestions basis C read hs hRead sign a).2 answer = b ↔
        evenTriple answer a.2.2 = b :=
  sampled_acceptance _ _ _ _

theorem tested_question_projects (a : OccurrenceCoin basis C read hs hRead sign)
    (answer : Fin 4) (b : Bit) :
    projectedBit (testedQuestions basis C read hs hRead sign a).1
      (testedQuestions basis C read hs hRead sign a).2 answer = b ↔
        (coinRow basis C read hs hRead sign a.1).kind.read answer a.2 = b :=
  sampled_acceptance _ _ _ _

end Papers.LowTotalDegree.ProjectionPCPFieldBitGameCoins

