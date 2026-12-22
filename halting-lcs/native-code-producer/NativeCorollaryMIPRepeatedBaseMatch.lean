import NativeCorollaryMIPWireMatch
import NativeCorollaryMIPLowerVerifier

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 2400
namespace HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch
open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeActualRootPackets NativeRowSyntax NativeRowEmitter
open NativeCorollaryVerifierCode NativeMIPVerifierCode NativeMIPFairGame
open NativeHaltingLCSSpecification.Packed NativeHaltingLCSSpecification
open NativeCorollarySampler ConcreteBaseLayout
noncomputable section
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)
variable (r : List Bool → RawInput) (hr : ComputableInPolyTime r encBits encRaw)
variable (u : Input)

attribute [local irreducible] outputData tiles marks

abbrev compiledVerifier := lowerVerifier eq es r hr
abbrev rsRuntime := unamplifiedCompiler eq es (r u)

theorem verifier_seed (w : Input) :
    (compiledVerifier eq es r hr).seedBits w = seedBits (rsRuntime eq es r w) := by
  simp only [compiledVerifier, lowerVerifier, makeVerifier, Function.comp_apply, rsRuntime]

theorem verifier_questions (w : Input) (j : ℕ) :
    ((compiledVerifier eq es r hr).alice (w,j),(compiledVerifier eq es r hr).bob (w,j)) =
      questions (rsRuntime eq es r w,j) := by
  simp only [compiledVerifier, lowerVerifier, makeVerifier, Function.comp_apply, rsRuntime, Prod.eta]

theorem verifier_answers (w : Input) : (compiledVerifier eq es r hr).answerBits w = 2 := rfl

theorem verifier_accept (w : Input) (j a b : ℕ) :
    (compiledVerifier eq es r hr).accept ((w,j),a,b) = numericAccept ((rsRuntime eq es r w,j),a,b) := by
  simp only [compiledVerifier, lowerVerifier, makeVerifier, Function.comp_apply, rsRuntime]

def concreteMatch (b : ℕ) (hf : Fits (rowsOf (rsRuntime eq es r u)) b)
    (hs : Sorted (rowsOf (rsRuntime eq es r u)))
    [Nonempty (Fin (rowsOf (rsRuntime eq es r u)).size)]
    (hx : (rowsOf (rsRuntime eq es r u)).size ≤ questionCount (compiledVerifier eq es r hr) u)
    (hy : b ≤ questionCount (compiledVerifier eq es r hr) u) :
    NativeMIPRepeatedCodec.Match (compiledVerifier eq es r hr) u
      (short (rsRuntime eq es r u) b hf hs) :=
  matchOfWire (compiledVerifier eq es r hr) u (rsRuntime eq es r u)
    (verifier_seed eq es r hr u) (verifier_answers eq es r hr u)
    (verifier_questions eq es r hr u) (verifier_accept eq es r hr u) b hf hs hx hy
end
end HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch

#print axioms HaltingLCS.NativeCorollaryMIPRepeatedBaseMatch.concreteMatch
