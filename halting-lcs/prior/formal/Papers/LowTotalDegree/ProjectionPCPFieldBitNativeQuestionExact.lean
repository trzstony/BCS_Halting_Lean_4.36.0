module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionWire
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawCodec
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurvePackets
public import Papers.LowTotalDegree.ProjectionPCPCompactNativeFieldNodes
import Mathlib.Tactic

/-! Native field questions agree with the literal compact PCP model,
including the affine line argument and shared inner/outer curve name. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionExact

open Cslib.Logic.PL Polynomial Papers.LowTotalDegree.Tuple
open Papers.LowTotalDegree.BCSHalting
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldCurves
open ProjectionPCPFieldBitNativeDrawCodec ProjectionPCPFieldBitNativeNameCodec
open ProjectionPCPFieldBitNativeQuestionWire ProjectionPCPFieldBitNativeCurvePreparation
open ProjectionPCPFieldBitNativeCurvePackets ProjectionPCPFieldBitNativeMoments
open ProjectionPCPFieldBitNativeCurveVector ProjectionPCPFieldBitNativeAmbient
open ProjectionPCPFieldBitNativeModulus ProjectionPCPFieldBitNativeLinePoint
open ProjectionPCPFieldBitNativeLineCandidateExact ProjectionPCPFieldBitNativeFieldOrder
open ProjectionPCPFieldBitNoisePacking ProjectionPCPFieldBitNativeCodec
open ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPCompactCNF ProjectionPCPCompactGame ProjectionPCPCompactNativeModel
open ProjectionPCPCompactNativeClausePackets ProjectionPCPCompactNativeFieldNodes
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters
open ProjectionPCPFieldFromFormula

local notation "Bit" => ZMod 2

variable (φ : CNF ℕ) (v : Vector Bit (fieldBits (size φ) + 1))
variable (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))
variable (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)

local notation "N" => size φ
local notation "K" => fieldBits N
local notation "F" => AdjoinRoot (Modulus v)

def rawSetup : QuerySetup :=
  (((N, K, residueBoolWord v), chosenFieldWords N), nativeClauses φ)

variable [Fact (Irreducible (Modulus v))]

local instance : Finite F :=
  Finite.of_equiv (Fin (Modulus v).natDegree → Bit)
    (AdjoinRoot.powerBasisAux (Fact.out : Irreducible (Modulus v)).ne_zero).equivFun.symm.toEquiv
local instance : Fintype F := Fintype.ofFinite (α := F)
local instance : DecidableEq F := Classical.decEq _

local notation "C" => config φ v hm hd hφ h₃
local notation "E" => labels φ v hm hd
local notation "W" => word φ v hm hd
local notation "D" => Draw F (outerDim N) (List.length (formula φ)) (innerDim N)


omit [Fact (Irreducible (Modulus v))] in
theorem config_innerNodes : (C).innerNodes = nodes4 φ v hm hd := rfl
omit [Fact (Irreducible (Modulus v))] in
theorem config_outerNodes : (C).outerNodes = nodes3 φ v hm hd := rfl

set_option maxHeartbeats 900000 in
-- The compact node arrays share the exact field and width witnesses.
theorem innerWords_agree (j : Job F (outerDim N) (formula φ).length) (t u : F)
    (w : Fin (innerDim N) → F) :
    innerNodeWords ((rawSetup φ v).1, !(jobWire E W j).isLeft, W t, encodePoint v hm hd w, W u) =
      List.ofFn (fun a => W (innerParameters C j a)) := by
  cases j with
  | inl l =>
    have h := congrArg (List.take 1) (nativeNodes4_exact φ hφ v hm hd)
    simpa [innerNodeWords, rawSetup, jobWire, innerParameters, innerCount, List.take_take,
      List.ofFn_succ, config_innerNodes φ v hm hd hφ h₃] using h
  | inr jw =>
    simpa [innerNodeWords, rawSetup, jobWire, innerParameters, innerCount,
      config_innerNodes φ v hm hd hφ h₃] using
      nativeNodes4_exact φ hφ v hm hd

set_option maxHeartbeats 900000 in
-- Reduce the compact nodes before rewriting each native moment.
theorem innerTargets_agree (hLead : v.get (Fin.last K) = 1)
    (j : Job F (outerDim N) (formula φ).length) (t u : F)
    (w : Fin (innerDim N) → F) :
    innerTargetMoments
        ((rawSetup φ v).1, !(jobWire E W j).isLeft, W t, encodePoint v hm hd w, W u) =
      List.ofFn (fun a => encodePoint v hm hd (innerTargets (s := innerDim N) C j t a)) := by
  cases j with
  | inl l =>
    simp [innerTargetMoments, innerTargetsOf, rawSetup, jobWire, innerTargets, innerCount,
      List.ofFn_succ, word, nativeMoments_value_exact v hm hd hLead]
  | inr jw =>
    have hN := nativeNodes3_exact φ hφ v hm hd
    simp only [word] at hN
    simp [innerTargetMoments, innerTargetsOf, rawSetup, jobWire, innerTargets, innerCount,
      List.ofFn_succ, innerClausePoints, word, hN, nativeMoments_value_exact v hm hd hLead,
      config_outerNodes φ v hm hd hφ h₃]

theorem actualInnerPoint_exact (hLead : v.get (Fin.last K) = 1)
    (j : Job F (outerDim N) (formula φ).length) (t u : F)
    (w : Fin (innerDim N) → F) :
    actualInnerPoint (rawSetup φ v, jobWire E W j, (W t, encodePoint v hm hd w), W u) =
      encodePoint v hm hd (innerPoint C j t w u) := by
  have hk : 0 < K := (by decide : 0 < 2).trans_le (bits_two N)
  have he := chosenFieldWords_bound (size_gt_two φ hφ)
  have hA := innerWords_agree φ v hm hd hφ h₃ j t u w
  have hB := innerTargets_agree φ v hm hd hφ h₃ hLead j t u w
  unfold actualInnerPoint nativeInnerCurvePoint
  rw [Function.comp_apply]
  unfold innerCurveQuery
  dsimp only
  rw [hA, hB]
  exact nativeCurveVector_value_exact v hm hd hk he hLead (innerParameters C j)
    (innerTargets C j t) w u (innerParameters_injective C j)

omit [Fact (Irreducible (Modulus v))] in
theorem packedTargets_exact (j : Fin (formula φ).length) :
    packedTargets (rawSetup φ v, j.val) =
      List.ofFn (fun i : Fin 3 => encodePoint v hm hd ((C).clausePoints j i)) := by
  unfold packedTargets rawSetup
  rw [nativeClauses_exact φ hφ v hm hd h₃]
  simp [j.isLt]

set_option maxHeartbeats 900000 in
-- Match the compact placement and column arrays before curve evaluation.
theorem outerClausePoint_exact (hLead : v.get (Fin.last K) = 1) (j : Fin (formula φ).length)
    (w : Fin (outerDim N) → F) (t : F) :
    outerClausePoint (rawSetup φ v, j.val, encodePoint v hm hd w, W t) =
      encodePoint v hm hd (outerPoint C (.inr (j, w)) t) := by
  have hk : 0 < K := (by decide : 0 < 2).trans_le (bits_two N)
  have he := chosenFieldWords_bound (size_gt_two φ hφ)
  unfold outerClausePoint nativeOuterCurvePoint
  rw [Function.comp_apply]
  unfold outerCurveQuery
  have ht := packedTargets_exact φ v hm hd hφ h₃ j
  rw [ht]
  change nativeCurveVector
      (prepareParams ((rawSetup φ v).1, W t),
        ((chosenFieldWords N).take 3).zip
          (List.ofFn (fun i : Fin 3 => encodePoint v hm hd ((C).clausePoints j i))),
        encodePoint v hm hd w) = _
  rw [nativeNodes3_exact φ hφ v hm hd, ← config_outerNodes φ v hm hd hφ h₃]
  exact nativeCurveVector_value_exact v hm hd hk he hLead ((C).outerNodes) ((C).clausePoints j) w t
    (C).outerInjective

set_option maxHeartbeats 720000 in
-- Instantiate the affine-line evaluator at the exact inner dimension and field width.
theorem encodedInnerLine (hLead : v.get (Fin.last K) = 1)
    (l : LocalVerifierSampler.Line F (innerDim N)) (t : F) :
    innerLinePoint (rawSetup φ v, lineWire E l, W t) =
      pointWire W (CanonicalVerifierLines.point E l t) := by
  have h := nativeLinePoint_exact (n := N) true v hm hd hLead l (residueEncode v hm hd t)
  rw [residueDecode_encode] at h
  simpa only [innerLinePoint, setupLayout, setupModulus, rawSetup, lineWire,
    canonicalPair, word, ProjectionPCPCompactNativeModel.labels, pointWire, encodePoint,
    encodedWord_eq, ambientDim, Bool.true_eq] using! h

set_option maxHeartbeats 720000 in
-- Instantiate the affine-line evaluator at the exact outer dimension and field width.
theorem encodedOuterLine (hLead : v.get (Fin.last K) = 1)
    (l : LocalVerifierSampler.Line F (outerDim N)) (t : F) :
    outerLinePoint (rawSetup φ v, lineWire E l, W t) =
      pointWire W (ProjectionPCPFieldSampler.outerPoint C (.inl l) t) := by
  rw [outer_line]
  have h := nativeLinePoint_exact (n := N) false v hm hd hLead l (residueEncode v hm hd t)
  rw [residueDecode_encode] at h
  simpa only [outerLinePoint, setupLayout, setupModulus, rawSetup, lineWire,
    canonicalPair, word, ProjectionPCPCompactNativeModel.labels, pointWire, encodePoint,
    encodedWord_eq, config, formulaConfig, ambientDim, Bool.false_eq_true, ↓reduceIte] using! h

theorem noise_exact (j : Job F (outerDim N) (formula φ).length) (t : F)
    (w : Fin (innerDim N) → F) :
    (fun i => (innerCurve C j t w i).coeff (innerCount j)) = w := by
  funext i
  exact curve_coeff_noise _ (innerParameters_injective C j) _ _ _

set_option maxHeartbeats 1000000 in
-- Compare the exact public names after reducing each private tag.
theorem nativeQuestions_exact (hLead : v.get (Fin.last K) = 1) (r : D) :
    nativeQuestions (rawSetup φ v, drawWire E W r) =
      (nameWire E W (left C r), nameWire E W (right C r)) := by
  cases r with
  | line j l t =>
    simp only [nativeQuestions, drawWire, Sum.elim_inl,
      ProjectionPCPFieldBitNativeQuestionWire.lineQuestions, left, right, questions,
      ProjectionPCPFieldSampler.lineQuestions, nameWire]
    rw [encodedInnerLine φ v hm hd hLead l t]
    rfl
  | inner j t w u =>
    simp only [nativeQuestions, drawWire, Sum.elim_inr, Sum.elim_inl,
      ProjectionPCPFieldBitNativeQuestionWire.innerQuestions, left, right, questions,
      ProjectionPCPFieldSampler.innerQuestions, curveQuestion, nameWire,
      noise_exact φ v hm hd hφ h₃ j t w]
    rw [show pointWire W w = encodePoint v hm hd w from rfl]
    rw [actualInnerPoint_exact φ v hm hd hφ h₃ hLead j t u w]
    rfl
  | outer j t w =>
    cases j with
    | inl l =>
      simp only [nativeQuestions, drawWire, Sum.elim_inr,
        ProjectionPCPFieldBitNativeQuestionWire.outerQuestions,
        ProjectionPCPFieldBitNativeQuestionWire.outerPoint, outerLineData, jobWire,
        Sum.elim_inl, left, right, questions, ProjectionPCPFieldSampler.outerQuestions,
        curveQuestion, nameWire, noise_exact φ v hm hd hφ h₃ (.inl l) t w]
      rw [encodedOuterLine φ v hm hd hφ h₃ hLead l t]
    | inr j =>
      obtain ⟨a, b⟩ := j
      simp only [nativeQuestions, drawWire, Sum.elim_inr,
        ProjectionPCPFieldBitNativeQuestionWire.outerQuestions,
        ProjectionPCPFieldBitNativeQuestionWire.outerPoint, outerClauseData, jobWire,
        left, right, questions, ProjectionPCPFieldSampler.outerQuestions,
        curveQuestion, nameWire, noise_exact φ v hm hd hφ h₃ (.inr (a, b)) t w]
      rw [show pointWire W b = encodePoint v hm hd b from rfl]
      rw [outerClausePoint_exact φ v hm hd hφ h₃ hLead a b t]
      rfl

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionExact
