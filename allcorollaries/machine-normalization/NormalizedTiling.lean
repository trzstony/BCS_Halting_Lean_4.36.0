import NormalizeCorrect
import SeparatorWindowCompiler

/-! Compose the arbitrary-input normalizer with the previously checked
designated windows and finite marked algebra. -/

namespace HaltingLCS.NormalizedTiling

open Turing
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.MarkedReturn HaltingLCS.HardwiredInput HaltingLCS.NormalizeCorrect
open HaltingLCS.DesignatedCorner HaltingLCS.NormalizedMachineBridge
open HaltingLCS.SeparatorWindowCompiler HaltingLCS.MarkedWindowCompiler

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
  [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

def compiledTiles (M : TM0.Machine Γ Λ) (input : List Γ) : Wang.TileSet :=
  tiles (normalize M input) leftMark

def compiledMarks (M : TM0.Machine Γ Λ) (input : List Γ) :
    Finset (Fin (compiledTiles M input).length) :=
  marks (normalize M input) leftMark

theorem halts_iff_designated_tiling (M : TM0.Machine Γ Λ) (input : List Γ) :
    (TM0.eval M input).Dom ↔ HasDesignatedPeriodicTiling (compiledTiles M input)
      (compiledMarks M input) :=
  (halts_iff_normalized_accepts_at_left M input).trans
    (designated_tiling_iff_left_returning (normalize M input) leftMark).symm

theorem halts_iff_finite_marked_model (M : TM0.Machine Γ Λ) (input : List Γ) :
    (TM0.eval M input).Dom ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (φ : FreeAlgebra (ZMod 2) (TilingGenerator (compiledTiles M input).length) →ₐ[ZMod 2] R),
        φ (markExpression (compiledMarks M input)).polynomial ≠ 0 ∧
        ∀ p ∈ tilingRelators (compiledTiles M input), φ p.polynomial = 0 :=
  (halts_iff_normalized_accepts_at_left M input).trans
    (left_returning_iff_finite_marked_model (normalize M input) leftMark)

def siteCount (Γ Λ : Type) [Fintype Γ] [Fintype Λ] (n : ℕ) : ℕ :=
  4 * (2 * Fintype.card Γ ^ 2) * (2 * (n + 1) + 2 * Fintype.card Λ + 3 + 1)

theorem compiled_tile_count (M : TM0.Machine Γ Λ) (input : List Γ) :
    (compiledTiles M input).length ≤ siteCount Γ Λ input.length ^ 6 := by
  simpa only [compiledTiles, alphabet_count, control_count, siteCount] using
    tile_count (normalize M input) leftMark

theorem compiled_forbidden_count (M : TM0.Machine Γ Λ) (input : List Γ) (vertical : Bool) :
    (forbiddenPairs (compiledTiles M input) vertical).length ≤ siteCount Γ Λ input.length ^ 12 := by
  simpa only [compiledTiles, alphabet_count, control_count, siteCount] using
    forbidden_count (normalize M input) leftMark vertical

end HaltingLCS.NormalizedTiling

#print axioms HaltingLCS.NormalizedTiling.halts_iff_designated_tiling
#print axioms HaltingLCS.NormalizedTiling.halts_iff_finite_marked_model
#print axioms HaltingLCS.NormalizedTiling.compiled_tile_count
#print axioms HaltingLCS.NormalizedTiling.compiled_forbidden_count
