import NativeCorollaryFairPacked
import NativeCorollaryQuestionWidth
import NativeCorollaryBinaryLanguage

/-! The directly constructed short-answer protocol for any RE language.
This is the constant-gap, unrepeated protocol in cor:mip, before its
identification with the generic MIP* verifier language class. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 5000
namespace HaltingLCS.NativeHaltingLCSSpecification.Packed

open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets NativeRowSyntax SortedBaseRows
open NativeLocalTemplates NativeRowEmitter NativeCorollaryCommunication NativeCorollaryVerifierCode
attribute [local irreducible] outputData tiles marks

theorem cor_mip_short_protocol {P : List Bool → Prop} (hP : REPred P) :
    ∃ (rows : List Bool → Table) (qBits : List Bool → ℕ) (gap : ℝ),
      0 < gap ∧ ComputableInPolyTime rows encBits tableEncoding ∧
      ComputableInPolyTime qBits encBits encUnary ∧
      (∃ c d : ℕ, ∀ w, qBits w ≤ c + d * Nat.clog 2 (w.length+2)) ∧
      (∀ w i, (questions (rows w,i)).1 < 2 ^ qBits w ∧
              (questions (rows w,i)).2 < 2 ^ qBits w) ∧
      ∀ w, FairPromise (sortAll (baseArray (rows w))) gap (P w) := by
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  obtain ⟨r,_,hr,hH,_⟩ := re_halts_fixed_bits hP
  obtain ⟨g,hg,h⟩ := unamplifiedCompiler_fair eq es
  refine ⟨unamplifiedCompiler eq es ∘ r,
    fun w => questionWidth 10 (SignedOutput eq es (r w)),g,hg,
    (unamplifiedCompiler_polytime eq es).comp hr,
    runtime_language_questionWidth_polytime eq es hr,
    runtime_language_width_logarithmic eq es hr,?_,?_⟩
  · intro w i
    obtain ⟨_,_,_,N,_,_⟩ := h (r w)
    have hp := Nat.zero_lt_of_lt (Classical.choice N).isLt
    have hLen : 0 < (unamplifiedCompiler eq es (r w)).length := by
      simpa [sortAll_size,baseArray] using hp
    change (questions (compileCompactBase 10 (SignedOutput eq es (r w)),i)).1 <
      2 ^ questionWidth 10 (SignedOutput eq es (r w)) ∧
      (questions (compileCompactBase 10 (SignedOutput eq es (r w)),i)).2 <
      2 ^ questionWidth 10 (SignedOutput eq es (r w))
    exact qu_lt_two_pow_width 10 (SignedOutput eq es (r w)) i hLen
  · intro w
    change FairPromise (sortAll (baseArray (unamplifiedCompiler eq es (r w)))) g (P w)
    rw [← propext (hH w)]
    exact h (r w)

end HaltingLCS.NativeHaltingLCSSpecification.Packed

#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.cor_mip_short_protocol
