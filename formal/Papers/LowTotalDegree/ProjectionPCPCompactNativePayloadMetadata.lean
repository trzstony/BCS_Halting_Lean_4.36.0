module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionExact
public import Papers.LowTotalDegree.ProjectionPCPShortNativePayload
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskExact
import Mathlib.Tactic

/-! The native draw metadata uses the exact per-question degrees and
auxiliary positions, literal nodes and signs, and equality masks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativePayloadMetadata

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
open ProjectionPCPFieldBitNativeMaskExact ProjectionPCPFieldBitNativeCoordinateCodec
open ProjectionPCPFieldBitNativeCoefficientMasks ProjectionPCPFieldBitNativeClauseMasks
open ProjectionPCPFieldBitClauses ProjectionPCPShortVerifier
open ProjectionPCPFieldFromFormula ProjectionPCPFieldBitNativeMaskCodec
open ProjectionPCPFieldBitNativeDrawMembership ProjectionPCPFieldBitNativeDrawSupport
open ProjectionPCPFieldBitNativeDrawDenominator ProjectionPCPFieldBitTicketDenominators
open ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitGameCoins
open ProjectionPCPShortNativeBranch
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

set_option maxHeartbeats 700000 in
-- Match the default outer evaluation node with the first chosen field word.
theorem evaluationWord_exact (r : D) :
    evaluationWord (Q, drawWire E W r) = W (evalAt C r) := by
  cases r with
  | line j l t => rfl
  | inner j t w u => rfl
  | outer j t w =>
    have h := congrArg (fun xs : List (List Bool) => xs[0]?)
      (nativeNodes4_exact φ hφ v hm hd)
    rw [List.getElem?_take_of_lt (by decide : 0 < 4)] at h
    have hh : (chosenFieldWords N)[0]? = some (W (nodes4 φ v hm hd 0)) := by
      simpa only [List.getElem?_ofFn, show 0 < 4 from by decide, dite_true] using! h
    unfold evaluationWord drawWire evalAt rawSetup
    simp only [Sum.elim_inr, List.headD_eq_head?_getD, List.head?_eq_getElem?, hh,
      Option.getD_some, config_innerNodes φ v hm hd hφ h₃]

theorem degree_exact (r : D) :
    leftDegree (Q, drawWire E W r) = allowedDegree (questions C r).1 := by
  cases r with
  | line j l t => rfl
  | inner j t w u => cases j <;> simp [leftDegree, curveIsClause, drawWire, rawSetup,
      jobWire, setupLayout, questions, ProjectionPCPFieldSampler.innerQuestions, curveQuestion,
      allowedDegree, innerCount]
  | outer j t w => cases j <;> simp [leftDegree, curveIsClause, drawWire, rawSetup,
      jobWire, setupLayout, questions, ProjectionPCPFieldSampler.outerQuestions, curveQuestion,
      allowedDegree, innerCount]

theorem aux_exact (r : D) :
    leftAux (drawWire E W r) = auxCount (questions C r).1 := by
  cases r with
  | line j l t => rfl
  | inner j t w u => cases j <;> rfl
  | outer j t w => cases j <;> rfl

set_option maxHeartbeats 700000 in
-- The dependent coefficient type carries the actual per-question width.
theorem leftWidth_exact (r : D) :
    leftWidth (Q, drawWire E W r) = Fintype.card (Width K (left C r)) := by
  rw [left, width_card]
  unfold leftWidth
  rw [degree_exact φ v hm hd hφ h₃, aux_exact φ v hm hd hφ h₃]
  simp only [fieldBitsOf, rawSetup]

include hφ in
theorem nameWidths_bound (i : Name F (outerDim N) (formula φ).length S) :
    2 ^ Fintype.card (Width K i) ≤ nativeLayoutFieldBudget
      (ProjectionPCPFieldBitNativeMaskWords.maskBudget N) := by
  apply ProjectionPCPFieldBitNativeMaskWords.maskBudget_bound (size_gt_two φ hφ)
  cases i with
  | inl a =>
    rw [width_card]
    have hd := allowedDegree_le a
    have hA : auxCount a ≤ 1 := by
      rcases a with _ | ⟨j, _, _⟩
      · exact Nat.zero_le 1
      · cases j
        · exact Nat.zero_le 1
        · exact le_rfl
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hd 1)) hA
  | inr b =>
    rw [bob_width_card]
    calc
      K = 1 * K := (one_mul _).symm
      _ ≤ (4 * S + 1) * K := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
      _ ≤ _ := Nat.le_succ _

theorem nativeNames_exact (hLead : v.get (Fin.last K) = 1) (r : D) :
    nativeNames (Q, drawWire E W r) = (KEY (left C r), KEY (right C r)) := by
  unfold nativeNames nameKey
  rw [nativeQuestions_exact φ v hm hd hφ h₃ hLead r]


end Papers.LowTotalDegree.ProjectionPCPCompactNativePayloadMetadata
