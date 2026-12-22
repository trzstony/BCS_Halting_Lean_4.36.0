import NativeCorollaryCommunicationRuntime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

set_option autoImplicit false
set_option maxHeartbeats 380000
namespace HaltingLCS.NativeCorollaryCommunication

open Turing.MultiTapeTM ComputableInPolyTime
open NativeLocalTemplates NativeRowEmitter
open NativeCorollaryVerifierCode NativeHaltingLCSSpecification

def maxCount (L : ℕ) (x : SignedInput) : ℕ :=
  max (compileCompactBase L x).length (alphabetSize L x)

def questionWidth (L : ℕ) (x : SignedInput) : ℕ := Nat.clog 2 (maxCount L x)

theorem maxCount_polytime (L : ℕ) :
    ComputableInPolyTime (maxCount L) encSignedInput encUnary :=
  unary_max.comp (((length_list rowEncoding).comp (compileCompactBase_polytime L)).prod
    (alphabetSize_polytime L))

theorem questionWidth_polytime (L : ℕ) :
    ComputableInPolyTime (questionWidth L) encSignedInput encUnary :=
  binary_clog_two.comp (unary_to_binary.comp (maxCount_polytime L))

theorem qu_lt_two_pow_width (L : ℕ) (x : SignedInput) (s : ℕ)
    (h : 0 < (compileCompactBase L x).length) :
    (questions (compileCompactBase L x,s)).1 < 2 ^ questionWidth L x ∧
    (questions (compileCompactBase L x,s)).2 < 2 ^ questionWidth L x := by
  have hq := questionIndices_lt L x s h
  have hm : maxCount L x ≤ 2 ^ questionWidth L x := Nat.le_pow_clog (by decide) _
  exact ⟨hq.1.trans_le ((le_max_left _ _).trans hm),
    hq.2.trans_le ((le_max_right _ _).trans hm)⟩

theorem width_logarithmic_wire {α : Type} {e : α ↪ List Bool} (L : ℕ)
    {f : α → SignedInput} (hf : ComputableInPolyTime f e encSignedInput) :
    ∃ c d : ℕ, ∀ p : α, questionWidth L (f p) ≤
      c + d * Nat.clog 2 ((e p).length + 1) := by
  have hmax := (maxCount_polytime L).comp hf
  obtain ⟨c,d,h⟩ := hmax.polyBounded_length.exists_le
  refine ⟨Nat.clog 2 c,d,fun p => ?_⟩
  apply Nat.clog_le_of_le_pow
  rw [pow_add, mul_comm d (Nat.clog 2 ((e p).length + 1)), pow_mul]
  have hp : maxCount L (f p) ≤ c * ((e p).length + 1)^d := by simpa using h p
  exact hp.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))

open NativeActualRootPackets (RawInput encRaw)
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)
attribute [local irreducible] outputData

theorem runtime_questionWidth_polytime :
    ComputableInPolyTime
      (fun p : RawInput => questionWidth 10 (SignedOutput eq es p)) encRaw encUnary :=
  (questionWidth_polytime 10).comp (signedOutput_polytime eq es)

theorem runtime_language_questionWidth_polytime {r : List Bool → RawInput}
    (hr : ComputableInPolyTime r encBits encRaw) :
    ComputableInPolyTime
      (fun w => questionWidth 10 (SignedOutput eq es (r w))) encBits encUnary :=
  (runtime_questionWidth_polytime eq es).comp hr

theorem runtime_language_width_logarithmic {r : List Bool → RawInput}
    (hr : ComputableInPolyTime r encBits encRaw) :
    ∃ c d : ℕ, ∀ w, questionWidth 10 (SignedOutput eq es (r w)) ≤
      c + d * Nat.clog 2 (w.length + 2) := by
  obtain ⟨c,d,h⟩ := width_logarithmic_wire 10 ((signedOutput_polytime eq es).comp hr)
  refine ⟨c,d,fun w => (h w).trans ?_⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.clog_mono_right 2
  simp

end HaltingLCS.NativeCorollaryCommunication

#print axioms HaltingLCS.NativeCorollaryCommunication.qu_lt_two_pow_width
#print axioms HaltingLCS.NativeCorollaryCommunication.runtime_language_questionWidth_polytime
#print axioms HaltingLCS.NativeCorollaryCommunication.runtime_language_width_logarithmic
