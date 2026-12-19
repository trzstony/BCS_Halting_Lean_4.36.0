module

public import Papers.LowTotalDegree.ProjectionPCPCompactEmitterFinal
public import Papers.LowTotalDegree.ProjectionPCPCompactNativePayloadExact
public import Papers.LowTotalDegree.ProjectionPCPShortNativeTicketPermutation
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulusCorrect
public import Papers.LowTotalDegree.ProjectionPCPIndexedHardness
public import Papers.LowTotalDegree.ProjectionPCPFoldNativeHardness

/-! The exact polynomial-time compiler for the manuscript's projection,
three-player XOR, and normalized Bell hardness theorems. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPManuscriptHardness

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity
open Papers.LowTotalDegree.Tuple
open ProjectionPCPCompactGame ProjectionPCPCompactCNF ProjectionPCPCompactNativeModel
open ProjectionPCPCompactNativeCounts ProjectionPCPCompactNativeSetup
open ProjectionPCPCompactEmitterGlue ProjectionPCPCompactNativePayloadExact
open ProjectionPCPFieldBitNativeModulusCorrect ProjectionPCPFieldBitChosenField
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeModulus
open ProjectionPCPFieldBitNativeDrawDenominator ProjectionPCPFieldBitNativeQuestionExact
open ProjectionPCPFieldBitNativeDrawLayout ProjectionPCPFieldBitNativeDrawCodec
open ProjectionPCPShortNativePayload
open ProjectionPCPShortNativeTicketPermutation ProjectionPCPShortNativeBranchExact
open ProjectionPCPNativeHardness ProjectionPCPNativeTicketTable
open ProjectionPCPProjectionPromise ProjectionPCPIndexedHardness
open ProjectionPCPFoldNativeHardness ProjectionPCPFoldNativeRows
open ProjectionPCPFieldFromFormula ProjectionPCPChosenParameters ProjectionPCPGap

theorem exactEmitter : ExactEmitter compiledTickets :=
  ProjectionPCPCompactEmitterFinal.exactEmitter

theorem projection_npHard : PromiseProblem.NPHard wireEncoding (problem absGap absGap_pos) :=
  npHard_of_exact_emitter compiledTickets compiledTickets_polytime exactEmitter

theorem indexed_projection_npHard :
    PromiseProblem.NPHard ProjectionPCPIndexedWire.encoding indexedProblem :=
  indexed_npHard_of_exact_emitter compiledTickets compiledTickets_polytime exactEmitter

/-- The very reduction witnessing projection hardness has logarithmic
question length, on both roles independently. -/
theorem indexed_projection_reduction :
    let enc := emittedIndexed compiledTickets
    ComputableInPolyTime enc encCNF ProjectionPCPIndexedWire.encoding ∧
    (∀ φ ∈ (NonemptyGap (1 - gamma₀)).yes, enc φ ∈ indexedProblem.yes) ∧
    (∀ φ ∈ (NonemptyGap (1 - gamma₀)).no, enc φ ∈ indexedProblem.no) ∧
    ∃ A D : ℕ, ∀ φ : CNF ℕ,
      let u := enc φ
      let B := Nat.size A + D * (Nat.log2 (encCNF φ).length + 1)
      (∀ x : ProjectionPCPIndexedWire.Alice u, (encNat x.val).length ≤ B) ∧
      (∀ y : ProjectionPCPIndexedWire.Bob u, (encNat y.val).length ≤ B) := by
  have h := emittedIndexed_correct compiledTickets exactEmitter
  exact ⟨emittedIndexed_polytime compiledTickets compiledTickets_polytime, h.1, h.2,
    takes_logarithmic_questions compiledTickets compiledTickets_polytime⟩

theorem xor_npHard (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    PromiseProblem.NPHard nativeOutputEncoding (xorProblem ε η h) :=
  xor_npHard_of_exact compiledTickets compiledTickets_polytime exactEmitter ε η hε hη h

theorem bell_npHard (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    PromiseProblem.NPHard nativeOutputEncoding (bellProblem ε η h) :=
  bell_npHard_of_exact compiledTickets compiledTickets_polytime exactEmitter ε η hε hη h

theorem xor_additive (d : ℝ) (hd : 0 ≤ d) (h : d < 1 / 4) :
    HasEstimateReduction false (fun v z => |z - v| ≤ d) :=
  xor_additive_of_exact compiledTickets compiledTickets_polytime exactEmitter d hd h

theorem xor_one_sided (r : ℝ) (hr : 1 ≤ r) (h : r < 2) :
    HasEstimateReduction false (fun v z => v / r ≤ z ∧ z ≤ v) :=
  xor_one_sided_of_exact compiledTickets compiledTickets_polytime exactEmitter r hr h

theorem bell_additive (d : ℝ) (hd : 0 ≤ d) (h : d < 1 / 2) :
    HasEstimateReduction true (fun v z => |z - v| ≤ d) :=
  bell_additive_of_exact compiledTickets compiledTickets_polytime exactEmitter d hd h

theorem bell_two_sided (r : ℝ) (hr : 1 ≤ r) :
    HasEstimateReduction true (fun v z => v / r ≤ z ∧ z ≤ r * v) :=
  bell_two_sided_of_exact compiledTickets compiledTickets_polytime exactEmitter r hr

end Papers.LowTotalDegree.ProjectionPCPManuscriptHardness
