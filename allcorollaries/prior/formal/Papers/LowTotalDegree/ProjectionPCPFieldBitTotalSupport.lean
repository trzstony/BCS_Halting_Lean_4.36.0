module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitSupportSize
public import Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitGame
import Mathlib.Tactic

/-! Compose the exact branch cardinalities and bound the deduplicated
projection-game question alphabets by the enumerated private support. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitTotalSupport

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitGameCoins
open ProjectionPCPFieldBitSupportSize ProjectionPCPFieldBitExplicitGame
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPExplicitProjection

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
  {m ℓ q s k : ℕ} (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

def maximumVectorCount (s : ℕ) (Q : ℕ) : ℕ := 2 * Q ^ (4 * s + 1)

theorem shortCoin_card_le :
    Fintype.card (ShortCoin basis C read hs hRead sign) ≤
      let D := Fintype.card (Draw F m ℓ s)
      let Q := Fintype.card F
      let M := maximumVectorCount s Q
      D * (6 * M ^ 2 + 12 * Q * (3 * M + 1)) := by
  let D := Fintype.card (Draw F m ℓ s)
  let Q := Fintype.card F
  let M := maximumVectorCount s Q
  let O := Fintype.card (OccurrenceCoin basis C read hs hRead sign)
  have ho : O ≤ D * (4 * Q) * 3 := occurrenceCoin_card_le basis C read hs hRead sign
  have hu : Fintype.card (UniformCoin C s k) ≤ D * (2 * (M ^ 2 * 3)) :=
    uniformCoin_card_le basis C
  have hr : Fintype.card (RepairCoin basis C read hs hRead sign) ≤ O * (M * 3) :=
    repairCoin_card_le basis C read hs hRead sign
  change _ ≤ D * (6 * M ^ 2 + 12 * Q * (3 * M + 1))
  rw [Fintype.card_sum, Fintype.card_sum]
  calc
    _ ≤ D * (2 * (M ^ 2 * 3)) + (O * (M * 3) + O) := Nat.add_le_add hu (Nat.add_le_add_right hr O)
    _ ≤ D * (2 * (M ^ 2 * 3)) + (D * (4 * Q) * 3 * (M * 3) + D * (4 * Q) * 3) :=
      Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ ho) ho) _
    _ = _ := by ring

theorem actualDraw_card_le :
    Fintype.card (ActualDraw basis C read hs hRead sign) ≤
      Fintype.card (ShortCoin basis C read hs hRead sign) :=
  Fintype.card_subtype_le _

theorem visibleAlice_card_le :
    Fintype.card (AliceName basis C read hs hRead sign) ≤
      Fintype.card (ActualDraw basis C read hs hRead sign) := by
  classical
  rw [Fintype.card_coe]
  exact (Finset.card_image_le).trans_eq Finset.card_univ

theorem visibleBob_card_le :
    Fintype.card (BobName basis C read hs hRead sign) ≤
      Fintype.card (ActualDraw basis C read hs hRead sign) := by
  let _ : DecidableEq (Coordinate (Width k : Name F m ℓ s → Type)) := Classical.decEq _
  rw [Fintype.card_coe]
  exact (Finset.card_image_le).trans_eq Finset.card_univ

end Papers.LowTotalDegree.ProjectionPCPFieldBitTotalSupport

