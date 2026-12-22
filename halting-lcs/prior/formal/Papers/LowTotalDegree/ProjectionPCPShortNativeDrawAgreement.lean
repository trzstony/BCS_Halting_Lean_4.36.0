module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeCaseAgreement
public import Papers.LowTotalDegree.ProjectionPCPShortNativePayload
public import Papers.LowTotalDegree.ProjectionPCPShortNativeTicketPermutation
import Mathlib.Tactic

/-! Compose the two endpoint loops and the constraint loop. The native
metadata bridge is independent of the actual finite field representation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeDrawAgreement

open Papers.LowTotalDegree.Tuple BCSHalting.RecoveryPuncturedDesign
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLaw
open ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitGameCoins
open ProjectionPCPFieldBitTicketDenominators ProjectionPCPFieldBitNativeNameCodec
open ProjectionPCPFieldBitNativeCoordinateCodec ProjectionPCPFieldBitNativeMaskExact
open ProjectionPCPFieldBitNativeMaskWords ProjectionPCPFieldBitNativeQuestionWire
open ProjectionPCPShortNativePayload ProjectionPCPShortNativeBranch
open ProjectionPCPShortNativeBranchExact ProjectionPCPShortNativeVisibleCodec
open ProjectionPCPShortNativeTicketPermutation ProjectionPCPShortNativeConstraintLoops
open ProjectionPCPShortNativeCaseAgreement ProjectionPCPShortVerifier

local notation "Bit" => ZMod 2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
  {m ℓ q s k : ℕ} (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
  (e : F ≃ Fin q) (word : F ↪ List Bool)

local notation "I₀" => (Width k : Name F m ℓ s → Type)
local notation "KEY" => nameKey e word

set_option maxHeartbeats 700000 in
-- Compare native lists only after exact names, cardinalities and tested rows are supplied.
theorem emitDraw_of_metadata (p : Input) (r : Draw F m ℓ s)
    (hNames : nativeNames (p.1.1, p.2) = (KEY (left C r), KEY (right C r)))
    (hLeft : leftWidth (p.1.1, p.2) = Fintype.card (I₀ (left C r)))
    (hRight : fieldBitsOf p.1.1 = Fintype.card (I₀ (right C r)))
    (hD : denominator p = drawDenominator C r)
    (hBudget : ∀ i : Name F m ℓ s,
      2 ^ Fintype.card (I₀ i) ≤ nativeLayoutFieldBudget (maskBudget (setupLayout p.1.1)))
    (hEq : ∀ v : Point (I₀ (right C r)) Bit,
      equalityRow (eqPayload (p.1.1, p.2), maskWire (right C r) v.val) =
        rowWire (code KEY) (.tested (equalityConstraint basis C r v)))
    (hOpt : optionalClause (p.1.1, p.2) = (clausePair basis C read hs hRead sign r).map
      (Prod.map (fun c => rowWire (code KEY) (.tested c))
        (fun c => rowWire (code KEY) (.tested c)))) :
    (emitDraw p).Perm (semanticDraw basis C read hs hRead sign e word r) := by
  unfold emitDraw semanticDraw semanticUniform semanticConstraints
  dsimp only
  rw [hNames, hLeft, hRight, hD]
  apply List.Perm.append
  · apply List.Perm.append
    · exact emitUniform_perm KEY (left C r) (setupLayout p.1.1) (drawDenominator C r) (hBudget _)
    · exact emitUniform_perm KEY (right C r) (setupLayout p.1.1) (drawDenominator C r) (hBudget _)
  · exact emitConstraints_perm basis C read hs hRead sign KEY r (setupLayout p.1.1) _ _
      (drawDenominator C r) rfl hRight hBudget hEq hOpt

end Papers.LowTotalDegree.ProjectionPCPShortNativeDrawAgreement
