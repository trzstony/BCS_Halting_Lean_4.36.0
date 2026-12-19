module

public import Papers.LowTotalDegree.ProjectionPCPCompactNativePayloadMetadata
public import Papers.LowTotalDegree.ProjectionPCPCompactNativeEqualityPayload
public import Papers.LowTotalDegree.ProjectionPCPCompactNativeClausePayload
public import Papers.LowTotalDegree.ProjectionPCPShortNativePayload
public import Papers.LowTotalDegree.ProjectionPCPShortNativeCaseAgreement
public import Papers.LowTotalDegree.ProjectionPCPShortNativeDrawAgreement
import Mathlib.Tactic

/-! The native draw metadata uses the exact per-question degrees and
auxiliary positions, literal nodes and signs, and equality masks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativePayloadExact

open Cslib.Logic.PL Polynomial Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLaw
open ProjectionPCPFieldBitNativeNameCodec ProjectionPCPFieldBitNativeDrawCodec
open ProjectionPCPFieldBitNativeQuestionWire ProjectionPCPFieldBitNativeQuestionExact
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeFieldOrder
open ProjectionPCPFieldBitNativeLineCandidateExact ProjectionPCPFieldBitNativeModulus
open ProjectionPCPCompactCNF ProjectionPCPCompactGame ProjectionPCPCompactNativeModel
open ProjectionPCPCompactNativeClausePackets ProjectionPCPCompactNativeFieldNodes
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters
open ProjectionPCPShortNativePayload ProjectionPCPShortNativeConstraintLoops
open ProjectionPCPShortNativeBranchExact ProjectionPCPShortNativeVisibleCodec
open ProjectionPCPShortNativeRowCodec ProjectionPCPShortNativeRead
open ProjectionPCPFieldBitNativeMaskExact ProjectionPCPFieldBitNativeCoordinateCodec
open ProjectionPCPFieldBitNativeCoefficientMasks ProjectionPCPFieldBitNativeClauseMasks
open ProjectionPCPFieldBitClauses ProjectionPCPShortVerifier
open ProjectionPCPFieldFromFormula ProjectionPCPFieldBitNativeMaskCodec
open ProjectionPCPFieldBitNativeDrawMembership ProjectionPCPFieldBitNativeDrawSupport
open ProjectionPCPFieldBitNativeDrawDenominator ProjectionPCPFieldBitTicketDenominators
open ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitGameCoins
open ProjectionPCPShortNativeBranch ProjectionPCPShortNativeConstraintExact
open ProjectionPCPShortNativeCaseAgreement ProjectionPCPShortNativeTicketPermutation
open ProjectionPCPShortNativeDrawAgreement
open ProjectionPCPCompactNativePayloadMetadata ProjectionPCPCompactNativeEqualityPayload
open BCSHalting.RecoveryPuncturedDesign

local notation "Bit" => ZMod 2

variable (φ : CNF ℕ) (v : Vector Bit (fieldBits (size φ) + 1))
variable (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))
variable (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)
variable [Fact (Irreducible (Modulus v))]

local notation "N" => size φ
local notation "K" => fieldBits N
local notation "S" => innerDim N
local notation "F" => AdjoinRoot (Modulus v)

local instance : Finite F :=
  Finite.of_equiv (Fin (Modulus v).natDegree → Bit)
    (AdjoinRoot.powerBasisAux (Fact.out : Irreducible (Modulus v)).ne_zero).equivFun.symm.toEquiv
local instance : Fintype F := Fintype.ofFinite (α := F)
local instance : DecidableEq F := Classical.decEq _

local notation "C" => config φ v hm hd hφ h₃
local notation "E" => labels φ v hm hd
local notation "W" => word φ v hm hd
local notation "Q" => rawSetup φ v
local notation "BAS" => ProjectionPCPCompactNativeModel.basis φ v hm hd
local notation "D" => Draw F (outerDim N) (List.length (formula φ)) S
local notation "KEY" => nameKey E W

set_option maxHeartbeats 800000 in
-- Match the raw evaluator inputs before changing the semantic row representation.
theorem eqPayload_exact (hLead : v.get (Fin.last K) = 1) (r : D) :
    eqPayload (Q, drawWire E W r) =
      (((((K, residueBoolWord v), W (evalAt C r)), allowedDegree (questions C r).1),
        auxCount (questions C r).1), (KEY (left C r), KEY (right C r))) := by
  unfold eqPayload
  rw [evaluationWord_exact φ v hm hd hφ h₃ r, degree_exact φ v hm hd hφ h₃ r,
    aux_exact φ v hm hd hφ h₃ r, nativeNames_exact φ v hm hd hφ h₃ hLead r]
  simp only [rawSetup]

set_option maxHeartbeats 350000 in
-- Keep the exact numeric mask and the semantic typed row separate until both are normalized.
theorem equalityRow_exact (hLead : v.get (Fin.last K) = 1) (r : D)
    (p : Point (Width K (right C r)) Bit) :
    equalityRow (eqPayload (Q, drawWire E W r), maskWire (right C r) p.val) =
      rowWire (code KEY) (.tested (equalityConstraint BAS C r p)) := by
  rw [eqPayload_exact φ v hm hd hφ h₃ hLead r, equalityShape]
  have hp : maskWire (right C r) p.val = residueBoolWord (Vector.ofFn p.val) := by
    change List.ofFn (fun i => nativeFieldBit (p.val i)) =
      List.ofFn (fun i => nativeFieldBit ((Vector.ofFn p.val).get i))
    apply congrArg List.ofFn
    funext i
    rw [show (Vector.ofFn p.val).get i = p.val i from Vector.getElem_ofFn i.isLt]
  have hk : 0 < K := (by decide : 0 < 2).trans_le (bits_two N)
  unfold equalityRow
  dsimp only
  rw [hp, transposeShape]
  rw [show W (evalAt C r) = encodedFieldWord v hm hd (evalAt C r) from rfl,
    coefficientPacket_exact v hm hd hk hLead (evalAt C r) p.val,
    ProjectionPCPCompactNativeModel.basis]


local notation "RD" => ProjectionPCPCompactNativeModel.read φ v hm hd
local notation "R1" => ProjectionPCPCompactNativeModel.read_one φ v hm hd
local notation "INNER" => ProjectionPCPShortChosenGame.chosen_inner N (size_gt_two φ hφ)
local notation "SIGN" => formulaSigns (formula φ) (width φ h₃)

theorem denominator_exact (cs : Counts) (hcs : cs = actualCounts C S) (r : D)
    (hr : allowed C r) :
    denominator ((Q, cs), drawWire E W r) = drawDenominator C r := by
  rw [hcs]
  have he : (!(drawJob (drawWire E W r)).isLeft, drawTag (drawWire E W r)) =
        (isClause (job r), kind r) := by
    cases r with
    | line j l t => cases j <;> rfl
    | inner j t w u => cases j <;> rfl
    | outer j t w => cases j <;> rfl
  have hd' := congrArg (fun p : Bool × Fin 3 => onKind ((actualCounts C S, p.1), p.2)) he
  exact hd'.trans (onKind_exact C r hr)

local notation "I₀" => (Width K : Name F (outerDim N) (List.length (formula φ)) S → Type)

set_option maxHeartbeats 1100000 in
-- Keep the numerical and dependent finite lists separate until applying their checked permutations.
theorem emitDraw_perm (hLead : v.get (Fin.last K) = 1) (cs : Counts)
    (hcs : cs = actualCounts C S) (r : D) (hr : allowed C r) :
    (emitDraw ((Q, cs), drawWire E W r)).Perm (semanticDraw BAS C RD INNER R1 SIGN E W r) := by
  have hRight : fieldBitsOf Q = Fintype.card (I₀ (right C r)) := by
    simp only [fieldBitsOf, rawSetup, right]
    change K = Fintype.card (Fin K)
    exact (Fintype.card_fin K).symm
  exact @emitDraw_of_metadata F _ _ _ _ (outerDim N) (List.length (formula φ)) (fieldSize N) S K
    BAS C RD INNER R1 SIGN E W ((Q, cs), drawWire E W r) r
    (nativeNames_exact φ v hm hd hφ h₃ hLead r) (leftWidth_exact φ v hm hd hφ h₃ r) hRight
    (denominator_exact φ v hm hd hφ h₃ cs hcs r hr)
    (nameWidths_bound φ v hφ)
    (equalityRow_exact φ v hm hd hφ h₃ hLead r)
    (ProjectionPCPCompactNativeClausePayload.optionalClause_exact φ v hm hd hφ h₃ hLead r)

end Papers.LowTotalDegree.ProjectionPCPCompactNativePayloadExact
