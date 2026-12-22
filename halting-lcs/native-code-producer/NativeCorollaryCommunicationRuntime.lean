import NativeCorollaryCommunication
import NativeRuntimeToHaltingLCS
import NativeCorollaryBinaryLanguage

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeCorollaryCommunication

open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets (RawInput encRaw fromPaired fromPaired_polytime)
open NativeCodeScopedTags (encName)
open NativeLocalTemplates NativeHaltingLCSSpecification
open NativeCorollaryVerifierCode

variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)

theorem signedOutput_polytime :
    ComputableInPolyTime (SignedOutput eq es) encRaw encSignedInput := by
  exact (digitize_polytime encName).comp
    (fromPaired_polytime eq es NativeKernelCompletePacketRuntime.packets_polytime
      NativeCompleteHonestCatalogue.catalogue_polytime)

theorem runtime_verifier_logarithmic :
    ∃ c d : ℕ, ∀ p : RawInput, ∀ s : ℕ,
      0 < (compileCompactBase 10 (SignedOutput eq es p)).length →
      let rs := compileCompactBase 10 (SignedOutput eq es p)
      let B := c + d * Nat.clog 2 ((encRaw p).length + 1)
      seedBits rs ≤ B ∧
      Nat.clog 2 ((questions (rs,s)).1 + 1) ≤ B ∧
      Nat.clog 2 ((questions (rs,s)).2 + 1) ≤ B ∧
      (encNat (questions (rs,s)).1).length ≤ B ∧
      (encNat (questions (rs,s)).2).length ≤ B :=
  verifier_logarithmic_wire 10 (signedOutput_polytime eq es)

theorem verifier_for_re_bits_input {P : List Bool → Prop} (hP : REPred P) :
    ∃ r : List Bool → RawInput, ∃ c d : ℕ,
      ComputableInPolyTime r encBits encRaw ∧
      (∀ w, halts (r w) ↔ P w) ∧
      ∀ w : List Bool, ∀ s : ℕ,
        0 < (compileCompactBase 10 (SignedOutput eq es (r w))).length →
        let rs := compileCompactBase 10 (SignedOutput eq es (r w))
        let B := c + d * Nat.clog 2 (w.length + 2)
        seedBits rs ≤ B ∧
        (encNat (questions (rs,s)).1).length ≤ B ∧
        (encNat (questions (rs,s)).2).length ≤ B := by
  obtain ⟨r,_,hr,hP',_⟩ := re_halts_fixed_bits hP
  obtain ⟨c,d,h⟩ := verifier_communication_logarithmic 10 ((signedOutput_polytime eq es).comp hr)
  exact ⟨r,c,d,hr,hP',h⟩

end HaltingLCS.NativeCorollaryCommunication

#print axioms HaltingLCS.NativeCorollaryCommunication.runtime_verifier_logarithmic
#print axioms HaltingLCS.NativeCorollaryCommunication.verifier_for_re_bits_input
