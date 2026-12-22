import NativeCorollaryAlgorithm
import NativeCorollaryQuestionWidth
import NativeCorollaryMIPLowerCode

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeHaltingLCSSpecification.Packed
open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets NativeRowSyntax SortedBaseRows NativeRowEmitter NativeLocalTemplates
open NativeCorollaryCommunication NativeCorollaryVerifierCode NativeMIPVerifierCode

noncomputable section
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)
attribute [local irreducible] outputData tiles marks

theorem table_nonempty (p : RawInput) : 0 < (unamplifiedCompiler eq es p).length := by
  obtain ⟨gap,_,h⟩ := unamplifiedCompiler_correct eq es
  obtain ⟨_,_,_,N,_,_⟩ := h p
  have hh := Nat.zero_lt_of_lt (Classical.choice N).isLt
  simpa [sortAll_size,baseArray] using hh

private theorem width_bounds (p : RawInput) (i : ℕ) :
    let rows := unamplifiedCompiler eq es p
    let width := questionWidth 10 (SignedOutput eq es p)
    (questions (rows,i)).1 < 2 ^ width ∧ (questions (rows,i)).2 < 2 ^ width := by
  change (questions (compileCompactBase 10 (SignedOutput eq es p),i)).1 <
    2 ^ questionWidth 10 (SignedOutput eq es p) ∧
    (questions (compileCompactBase 10 (SignedOutput eq es p),i)).2 <
    2 ^ questionWidth 10 (SignedOutput eq es p)
  exact qu_lt_two_pow_width 10 (SignedOutput eq es p) i (table_nonempty eq es p)

def lowerVerifier (r : List Bool → RawInput)
    (hr : ComputableInPolyTime r encBits encRaw) : Verifier :=
  makeVerifier (unamplifiedCompiler eq es ∘ r)
    (fun w => questionWidth 10 (SignedOutput eq es (r w)))
    ((unamplifiedCompiler_polytime eq es).comp hr)
    (runtime_language_questionWidth_polytime eq es hr)
    (fun w i _ => (width_bounds eq es (r w) i).1)
    (fun w i _ => (width_bounds eq es (r w) i).2)

theorem lowerVerifier_logarithmic (r : List Bool → RawInput)
    (hr : ComputableInPolyTime r encBits encRaw) :
    ∃ c d : ℕ, ∀ w,
      (lowerVerifier eq es r hr).questionBits w ≤ c + d * Nat.clog 2 (w.length+2) :=
  runtime_language_width_logarithmic eq es hr

end
end HaltingLCS.NativeHaltingLCSSpecification.Packed

#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.lowerVerifier
#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.lowerVerifier_logarithmic
