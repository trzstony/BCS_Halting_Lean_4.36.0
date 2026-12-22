module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionExact
public import Papers.LowTotalDegree.ProjectionPCPShortNativePayload
public import Papers.LowTotalDegree.ProjectionPCPShortNativeCaseAgreement
public import Papers.LowTotalDegree.ProjectionPCPShortNativeTicketPermutation
import Mathlib.Tactic

/-! Exact literal and auxiliary row payloads at the three selected
clause nodes, preserving the native visible tags. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeClausePayload

open Cslib.Logic.PL Polynomial Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLaw
open ProjectionPCPFieldBitNativeNameCodec ProjectionPCPFieldBitNativeDrawCodec
open ProjectionPCPFieldBitNativeQuestionWire ProjectionPCPFieldBitNativeQuestionExact
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeLineCandidateExact ProjectionPCPFieldBitNativeModulus
open ProjectionPCPCompactCNF ProjectionPCPCompactGame ProjectionPCPCompactNativeModel
open ProjectionPCPCompactNativeClausePackets ProjectionPCPCompactNativeFieldNodes
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters
open ProjectionPCPShortNativePayload ProjectionPCPShortNativeConstraintLoops
open ProjectionPCPShortNativeBranchExact ProjectionPCPShortNativeVisibleCodec
open ProjectionPCPShortNativeRowCodec
open ProjectionPCPFieldBitNativeMaskExact ProjectionPCPFieldBitNativeCoordinateCodec
open ProjectionPCPFieldBitNativeCoefficientMasks ProjectionPCPFieldBitNativeClauseMasks
open ProjectionPCPFieldBitClauses ProjectionPCPShortVerifier
open ProjectionPCPFieldFromFormula ProjectionPCPFieldBitNativeMaskCodec
open ProjectionPCPFieldBitNativeDrawMembership ProjectionPCPFieldBitNativeDrawSupport
open ProjectionPCPFieldBitNativeDrawDenominator ProjectionPCPFieldBitTicketDenominators
open ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitGameCoins
open ProjectionPCPShortNativeBranch ProjectionPCPShortNativeConstraintExact
open ProjectionPCPShortNativeCaseAgreement ProjectionPCPShortNativeTicketPermutation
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

private theorem nativeClauseNames_exact (hLead : v.get (Fin.last K) = 1) (r : D) :
    nativeNames (Q, drawWire E W r) = (KEY (left C r), KEY (right C r)) := by
  unfold nativeNames nameKey
  rw [nativeQuestions_exact φ v hm hd hφ h₃ hLead r]

local notation "RD" => ProjectionPCPCompactNativeModel.read φ v hm hd
local notation "R1" => ProjectionPCPCompactNativeModel.read_one φ v hm hd
local notation "INNER" => ProjectionPCPShortChosenGame.chosen_inner N (size_gt_two φ hφ)
local notation "SIGN" => formulaSigns (formula φ) (width φ h₃)

omit [Fact (Irreducible (Modulus v))] in
theorem compactNodeWord (i : Fin 3) :
    (chosenFieldWords N).getD (i.val + 1) [] = W ((C).innerNodes i.succ) := by
  have ht := congrArg (fun a : List (List Bool) => a[i.val + 1]?)
    (nativeNodes4_exact φ hφ v hm hd)
  have hlt : i.val + 1 < 4 := Nat.succ_lt_succ i.isLt
  rw [List.getElem?_take_of_lt hlt] at ht
  have he : (chosenFieldWords N)[i.val + 1]? = some (W (nodes4 φ v hm hd i.succ)) := by
    have hi : (⟨i.val + 1, hlt⟩ : Fin 4) = i.succ := Fin.ext rfl
    simpa only [List.getElem?_ofFn, hlt, dite_true, hi] using ht
  rw [List.getD_eq_getElem?_getD, he]
  rfl

omit [Fact (Irreducible (Modulus v))] in
include hm hd hφ in
theorem sign_exact (key : ProjectionPCPNativeTicketTable.Key) (j : Fin (List.length (formula φ)))
    (i : Fin 3) :
    clauseSign (Q, key, j.val) i.val = SIGN j i := by
  unfold clauseSign clauseAt rawSetup
  dsimp only
  rw [nativeClauses_exact φ hφ v hm hd h₃]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, i.isLt, dite_true,
    Option.getD_some]

private theorem nativeFieldBit_boolBit (b : Bool) : nativeFieldBit (boolBit b) = b := by
  cases b <;> decide

set_option maxHeartbeats 900000 in
-- The literal row is the coefficient mask evaluated at the exact nonzero forced node.
theorem literalWire_exact (hLead : v.get (Fin.last K) = 1) (j : Fin (List.length (formula φ)))
    (a : Fin (outerDim N) → F) (t : F) (R : Fin S → F[X]) (i : Fin 3) :
    literalWire (Q, KEY (clauseName j a t R), i.val) =
      code KEY (literalPosition BAS C RD INNER R1 j a t R i) := by
  let x := (C).innerNodes i.succ
  have hk := (by decide : 0 < 2).trans_le (bits_two N)
  have h := nativeLiteralMask_exact (d := 4 * S) v hm hd hk hLead (residueEncode v hm hd x)
  rw [residueDecode_encode] at h
  change (KEY (clauseName j a t R),
    nativeLiteralMask (((K, residueBoolWord v), (chosenFieldWords N).getD (i.val + 1) []),
      4 * S)) = _
  rw [compactNodeWord φ v hm hd hφ h₃ i]
  exact congrArg (fun w => (KEY (clauseName j a t R), w)) h

set_option maxHeartbeats 850000 in
-- Match the native last bit with the auxiliary coordinate of the clause code.
theorem witnessWire_exact (j : Fin (List.length (formula φ)))
    (a : Fin (outerDim N) → F) (t : F) (R : Fin S → F[X]) :
    witnessWire (Q, KEY (clauseName j a t R)) = code KEY (witnessPosition (k := K) j a t R) := by
  change (KEY (clauseName j a t R), nativeWitnessMask (4 * S, K)) =
    (KEY (clauseName j a t R), packedMask (witnessMask S K).val)
  rw [nativeWitnessMask_exact]

set_option maxHeartbeats 1000000 in
-- Reduce the concrete clause rows to their ordered literal and auxiliary slots.
theorem clauseRowPair_exact (hLead : v.get (Fin.last K) = 1)
    (j : Fin (List.length (formula φ))) (a : Fin (outerDim N) → F) (t : F) (R : Fin S → F[X]) :
    clauseRowPair (Q, KEY (clauseName j a t R), j.val) =
      (rowWire (code KEY) (.tested (productConstraint BAS C RD INNER R1 j a t R (SIGN j))),
        rowWire (code KEY) (.tested (zeroConstraint BAS C RD INNER R1 j a t R (SIGN j)))) := by
  let label := KEY (clauseName j a t R)
  change (((2, .inr (.inl (clauseSign (Q, label, j.val) 0, clauseSign (Q, label, j.val) 1)),
      [literalWire (Q, label, 0), literalWire (Q, label, 1), witnessWire (Q, label)]),
    (2, .inr (.inr (clauseSign (Q, label, j.val) 2)),
      [witnessWire (Q, label), literalWire (Q, label, 2)])) : RowWire × RowWire) = _
  rw [show clauseSign (Q, label, j.val) 0 = SIGN j 0 from sign_exact φ v hm hd hφ h₃ label j 0,
    show clauseSign (Q, label, j.val) 1 = SIGN j 1 from sign_exact φ v hm hd hφ h₃ label j 1,
    show clauseSign (Q, label, j.val) 2 = SIGN j 2 from sign_exact φ v hm hd hφ h₃ label j 2]
  rw [show literalWire (Q, label, 0) = _ from literalWire_exact φ v hm hd hφ h₃ hLead j a t R 0,
    show literalWire (Q, label, 1) = _ from literalWire_exact φ v hm hd hφ h₃ hLead j a t R 1,
    show literalWire (Q, label, 2) = _ from literalWire_exact φ v hm hd hφ h₃ hLead j a t R 2,
    witnessWire_exact φ v hm hd j a t R]
  simp only [rowWire, branch, ProjectionPCPShortNativeRead.kindWire, productConstraint,
    zeroConstraint, nativeFieldBit_boolBit]
  rfl

set_option maxHeartbeats 800000 in
-- A clause row is present exactly when the input draw has the clause curve tag.
theorem optionalClause_exact (hLead : v.get (Fin.last K) = 1) (r : D) :
    optionalClause (Q, drawWire E W r) = (clausePair BAS C RD INNER R1 SIGN r).map
      (Prod.map (fun c => rowWire (code KEY) (.tested c))
        (fun c => rowWire (code KEY) (.tested c))) := by
  cases r with
  | line j l t => rfl
  | inner j t w u =>
    cases j with
    | inl l => rfl
    | inr j =>
      obtain ⟨a, b⟩ := j
      have he := congrArg Prod.fst (nativeClauseNames_exact φ v hm hd hφ h₃ hLead
        (Draw.inner (.inr (a, b)) t w u))
      unfold optionalClause
      change some (clauseRowPair (Q, (nativeNames _).1, a.val)) = _
      rw [he]
      exact congrArg some (clauseRowPair_exact φ v hm hd hφ h₃ hLead a b t _)
  | outer j t w =>
    cases j with
    | inl l => rfl
    | inr j =>
      obtain ⟨a, b⟩ := j
      have he := congrArg Prod.fst (nativeClauseNames_exact φ v hm hd hφ h₃ hLead
        (Draw.outer (.inr (a, b)) t w))
      unfold optionalClause
      change some (clauseRowPair (Q, (nativeNames _).1, a.val)) = _
      rw [he]
      exact congrArg some (clauseRowPair_exact φ v hm hd hφ h₃ hLead a b t _)

end Papers.LowTotalDegree.ProjectionPCPCompactNativeClausePayload
