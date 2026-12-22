module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitGameCoins
import Mathlib.Tactic

/-! Exact weighted sum for all three branches of the short projection
game, including the endpoint reference and repair conditional laws. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitFullMass

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDrawMass
open ProjectionPCPFieldBitLaw ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitGameCoins
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortOccurrence
open BCSHalting RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Widths" => (Width k : Name F m ℓ s → Type)
local notation "AQ" => ProjectionPCPShortVerifier.AliceQuestion Widths
local notation "BQ" => Coordinate Widths
local notation "Score" => AQ × BQ → ℝ

def uniformMean (f : Score) : ℝ :=
  average C fun r => 𝔼 i : Fin 2, 𝔼 p : OrderedPair (Width k (endpoint C r i)) Bit,
    𝔼 t : Fin 3, f (uniformQuestions C ⟨r, ⟨i, (p, t)⟩⟩)

def repairMean (f : Score) : ℝ :=
  occurrenceAverage basis C read hs hRead sign fun _r c slot =>
    let p := c.position slot
    𝔼 t : Partner p.2, 𝔼 i : Fin 3,
      let l := chosenPair p.2 t
      f (.repair p.1 l, ⟨p.1, entry l i⟩)

def testedMean (f : Score) : ℝ :=
  occurrenceAverage basis C read hs hRead sign fun _ c slot => f (.tested c, c.position slot)

def shortAverage (f : Score) : ℝ :=
  (uniformMean C f + repairMean basis C read hs hRead sign f +
    testedMean basis C read hs hRead sign f) / 3

private theorem weighted_sum {I : Type} [Fintype I] (w : ℝ) (f : I → ℝ) :
    w * (𝔼 i, f i) = ∑ i, w / (Fintype.card I : ℝ) * f i := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum]
  ring

private theorem weighted_sum₂ {I J : Type} [Fintype I] [Fintype J] (w : ℝ) (f : I → J → ℝ) :
    w * (𝔼 i, 𝔼 j, f i j) =
      ∑ i, ∑ j, w / (Fintype.card I : ℝ) / (Fintype.card J : ℝ) * f i j := by
  simp only [weighted_sum]

theorem uniformMean_eq_sum (f : Score) :
    uniformMean C f / 3 =
      ∑ a : UniformCoin C s k,
        (shortMass basis C read hs hRead sign (.inl a) : ℝ) * f (uniformQuestions C a) := by
  unfold uniformMean
  rw [drawAverage_eq_sum, Finset.sum_div, Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  rw [Fintype.sum_sigma]
  have h :
      ((drawMass C r : ℝ) * (𝔼 i : Fin 2, 𝔼 p : OrderedPair (Width k (endpoint C r i)) Bit,
        𝔼 t : Fin 3, f (uniformQuestions C ⟨r, ⟨i, (p, t)⟩⟩))) / 3 =
      ((drawMass C r : ℝ) / 3) * (𝔼 i : Fin 2,
        𝔼 p : OrderedPair (Width k (endpoint C r i)) Bit,
          𝔼 t : Fin 3, f (uniformQuestions C ⟨r, ⟨i, (p, t)⟩⟩)) := by ring
  rw [h, weighted_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simpa only [shortMass, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Fintype.card_fin,
    Nat.cast_ofNat] using weighted_sum₂ ((drawMass C r : ℝ) / 3 / 2)
      (fun (p : OrderedPair (Width k (endpoint C r i)) Bit) (t : Fin 3) =>
        f (uniformQuestions C ⟨r, ⟨i, (p, t)⟩⟩))

theorem repairMean_eq_sum (hk : 2 ≤ k) (f : Score) :
    repairMean basis C read hs hRead sign f / 3 =
      ∑ a : RepairCoin basis C read hs hRead sign,
        (shortMass basis C read hs hRead sign (.inr (.inl a)) : ℝ) *
          f (repairQuestions basis C read hs hRead sign a) := by
  unfold repairMean
  rw [occurrenceAverage_eq_sum basis C read hs hRead sign hk, Finset.sum_div]
  conv_rhs => rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  let score (t : Partner (observedOccurrence basis C read hs hRead sign a).2) (i : Fin 3) :=
    f (repairQuestions basis C read hs hRead sign ⟨a, (t, i)⟩)
  let w : ℝ := occurrenceMass basis C read hs hRead sign a
  change w * (𝔼 t, 𝔼 i, score t i) / 3 = _
  rw [show w * (𝔼 t, 𝔼 i, score t i) / 3 = w / 3 * (𝔼 t, 𝔼 i, score t i) by ring]
  simpa only [shortMass, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
    Fintype.card_fin, Nat.cast_ofNat, w, score] using weighted_sum₂ (w / 3) score

theorem testedMean_eq_sum (hk : 2 ≤ k) (f : Score) :
    testedMean basis C read hs hRead sign f / 3 =
      ∑ a : OccurrenceCoin basis C read hs hRead sign,
        (shortMass basis C read hs hRead sign (.inr (.inr a)) : ℝ) *
          f (testedQuestions basis C read hs hRead sign a) := by
  unfold testedMean
  rw [occurrenceAverage_eq_sum basis C read hs hRead sign hk, Finset.sum_div]
  apply sum_congr rfl
  intro a _
  simp only [shortMass, Rat.cast_div, Rat.cast_ofNat, testedQuestions, observedOccurrence]
  ring

theorem shortAverage_eq_sum (hk : 2 ≤ k) (f : Score) :
    shortAverage basis C read hs hRead sign f =
      ∑ a : ShortCoin basis C read hs hRead sign,
        (shortMass basis C read hs hRead sign a : ℝ) *
          f (shortQuestions basis C read hs hRead sign a) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [shortAverage, add_div, shortQuestions]
  rw [uniformMean_eq_sum basis C read hs hRead sign,
    repairMean_eq_sum basis C read hs hRead sign hk,
    testedMean_eq_sum basis C read hs hRead sign hk]
  ring

end Papers.LowTotalDegree.ProjectionPCPFieldBitFullMass

