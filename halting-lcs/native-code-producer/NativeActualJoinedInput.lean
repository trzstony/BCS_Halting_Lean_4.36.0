import NativeActualRootPackets

/-! Match the actual paired-input compiler to a single register. In
particular, the literal branch, root-table inputs, and distinguished
marker all use exactly the same data and ordering. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeActualRootPackets

open NativeRootMassArithmetic (RegistryCompilerInput literalRootLaws)
open NativeCodeJoinedEmitter
open NativeLiteralFiveEmission
open NativeRootPacketWiring (packet)
open NativeCodeScopedTags (Name)
open NativeCodeWeightedJoin (Input assemble)

variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)

noncomputable def joinFromRegister (test : Test) (honest : HonestProducer)
    (z : RegistryCompilerInput) : Input Name :=
  ((fromDense z.1).map liftPublicRow,
    (runtime test honest z).map codeRows,[liftPublicLetter (root markerPair z.2 false)])

theorem fromPaired_joinFromRegister (test : Test) (honest : HonestProducer) (p : RawInput) :
    fromPaired eq es test honest p =
      assemble (joinFromRegister test honest (registryInput (countedPrefix eq es p))) := by
  have h := registryInput_matches (countedPrefix eq es p)
  change joined (compileTokens (countedPrefix eq es p),_) = _
  unfold joined joinInput joinFromRegister
  simp only [h.1,h.2]

theorem joinFromRegister_roots (test : Test) (honest : HonestProducer)
    (z : RegistryCompilerInput) :
    (joinFromRegister test honest z).2.1 =
      (literalRootLaws z).map (fun q => codeRows (packet test honest (z.2.length,q))) := by
  change ((literalRootLaws z).map (fun q => packet test honest (z.2.length,q))).map codeRows = _
  simp only [List.map_map,Function.comp_def]

theorem joinFromRegister_marker (test : Test) (honest : HonestProducer)
    (z : RegistryCompilerInput) :
    (assemble (joinFromRegister test honest z)).2 =
      [liftPublicLetter (root markerPair z.2 false)] := rfl

end HaltingLCS.NativeActualRootPackets

#print axioms HaltingLCS.NativeActualRootPackets.fromPaired_joinFromRegister
#print axioms HaltingLCS.NativeActualRootPackets.joinFromRegister_roots
