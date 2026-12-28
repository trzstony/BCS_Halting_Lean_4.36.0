import NativeRootPacketWiring
import NativeQuadraticFiveCompiler
import NativeQuadraticRegistryCompiler
import NativeCodeJoinedPostprocess
import NativeKernelCompletePacketRuntime
import NativeCompleteHonestCatalogue

/-! Derive the exact numeric root registries and mark from the same
paired universal countedPrefix that produces the five native relator branches.
No alternate parser, machine encoding, or hand-supplied label law. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
namespace HaltingLCS.NativeQuadraticJoinedCompiler

open Turing Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeQuadraticDense HaltingLCS.NativeRelatorSyntax HaltingLCS.NativeAlphabet
open HaltingLCS.NativeQuadraticFiveEmission
open HaltingLCS.NativeQuadraticRegistry
open HaltingLCS.NativeLiteralFiveEmission (markerPair root)
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeWindowEnumeration (binaryPair)
open HaltingLCS.NativeRootPacketWiring (Honest encHonest)
open HaltingLCS.NativeCodeJoinedEmitter (RootPacket encRootPacket)
open HaltingLCS.NativeCodeFourierTickets (Packet encPacket)

abbrev RawInput := ℕ × ℕ
def encRaw : RawInput ↪ List Bool := encPair encNat encNat

variable {nq ns : ℕ}
variable (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
variable (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns)

noncomputable def countedPrefix (p : RawInput) : ℕ × Output :=
  fixedCountedPrefix HaltingLCS.PairedUniversalSource.M₀' eq es
    (HaltingLCS.BinaryUniversalPrefix.tapeCode es (Nat.pair p.1 p.2))

theorem prefix_polytime : ComputableInPolyTime (countedPrefix eq es) encRaw encOutputWithTiles := by
  have h := (HaltingLCS.BinaryUniversalPrefix.tapeCode_polytime es).comp
    (binaryPair (fst encNat encNat) (snd encNat encNat))
  unfold countedPrefix
  exact (fixedCountedPrefix_polytime HaltingLCS.PairedUniversalSource.M₀' eq es).comp h

private def registryFromDenseWith (f : ℕ × Row → Row) (p : ℕ × DenseOutput) :
    RegistryCompilerInput :=
  ((p.1,p.2.2.1),f (p.1,p.2.2.2))

private theorem registryFromDenseWith_polytime {f : ℕ × Row → Row}
    (hf : ComputableInPolyTime f (encPair encUnary encBits) encBits) :
    ComputableInPolyTime (registryFromDenseWith f) (encPair encUnary encDenseOutput)
      encRegistryCompilerInput := by
  let hn := fst encUnary encDenseOutput
  let hd := snd encUnary encDenseOutput
  have hr : ComputableInPolyTime (fun p : ℕ × DenseOutput => p.2.2.1)
      (encPair encUnary encDenseOutput) (encList encBits) := hd.snd'.fst'
  have hm : ComputableInPolyTime (fun p : ℕ × DenseOutput => p.2.2.2)
      (encPair encUnary encDenseOutput) encBits := hd.snd'.snd'
  change ComputableInPolyTime (fun p : ℕ × DenseOutput => ((p.1,p.2.2.1),f (p.1,p.2.2.2)))
    (encPair encUnary encDenseOutput) (encPair (encPair encUnary (encList encBits)) encBits)
  exact (hn.prod hr).prod (hf.comp (hn.prod hm))

private def registryFromDense := registryFromDenseWith (fun p => pad p.1 p.2)

private theorem registryFromDense_polytime :
    ComputableInPolyTime registryFromDense (encPair encUnary encDenseOutput) encRegistryCompilerInput :=
  registryFromDenseWith_polytime pad_polytime

noncomputable def registryInput (p : ℕ × Output) : RegistryCompilerInput :=
  registryFromDense (alphabetSize p.1,denseOutput p)

theorem registryInput_polytime :
    ComputableInPolyTime registryInput encOutputWithTiles encRegistryCompilerInput :=
  registryFromDense_polytime.comp
    ((alphabetSize_polytime.comp (fst encUnary encOutput)).prod denseOutput_polytime)

theorem registryInput_matches (p : ℕ × Output) :
    (compileTokens p).1 = fromDense (registryInput p).1 ∧
    (compileTokens p).2 = root markerPair (registryInput p).2 false := by
  simp only [compileTokens,compileDense,registryInput,registryFromDense,registryFromDenseWith,and_self]

abbrev Test := NativeRootKernelChecks.Output → List Packet
abbrev HonestProducer := NativeRootKernelChecks.Input → Honest

noncomputable def runtime (test : Test) (honest : HonestProducer) (p : RegistryCompilerInput) :
    List RootPacket :=
  let width := p.2.length
  (literalRootLaws p).map (fun r => NativeRootPacketWiring.packet test honest (width,r))

theorem runtime_polytime {test : Test} {honest : HonestProducer}
    (ht : ComputableInPolyTime test NativeRootKernelChecks.encOutput (encList encPacket))
    (hh : ComputableInPolyTime honest NativeRootKernelChecks.encInput encHonest) :
    ComputableInPolyTime (runtime test honest) encRegistryCompilerInput (encList encRootPacket) := by
  let x := fst encRegistryCompilerInput encRootLaw
  let y := snd encRegistryCompilerInput encRootLaw
  have hn := (length_list encBool).comp (bitsToList.comp x.snd')
  exact mapWithInput literalRootLaws_polytime
    ((NativeRootPacketWiring.packet_polytime ht hh).comp (hn.prod y))

noncomputable def fromPaired (test : Test) (honest : HonestProducer) (p : RawInput) :
    NativeCodeJoinedEmitter.Output :=
  NativeCodeJoinedEmitter.joined
    (compileTokens (countedPrefix eq es p),
      runtime test honest (registryInput (countedPrefix eq es p)))

theorem fromPaired_polytime {test : Test} {honest : HonestProducer}
    (ht : ComputableInPolyTime test NativeRootKernelChecks.encOutput (encList encPacket))
    (hh : ComputableInPolyTime honest NativeRootKernelChecks.encInput encHonest) :
    ComputableInPolyTime (fromPaired eq es test honest) encRaw NativeCodeJoinedEmitter.encOutput := by
  have h := (runtime_polytime ht hh).comp (registryInput_polytime.comp (prefix_polytime eq es))
  have hf := compileTokens_polytime.comp (prefix_polytime eq es)
  exact NativeCodeJoinedEmitter.joined_polytime.comp (hf.prod h)

noncomputable def outputData (p : RawInput) : NativeCodeJoinedEmitter.Output :=
  fromPaired eq es NativeKernelCompletePacketRuntime.packets NativeCompleteHonestCatalogue.catalogue p

theorem outputData_polytime : ComputableInPolyTime (outputData eq es) encRaw NativeCodeJoinedEmitter.encOutput :=
  fromPaired_polytime eq es NativeKernelCompletePacketRuntime.packets_polytime
    NativeCompleteHonestCatalogue.catalogue_polytime

open NativeCodeJoinedEmitter NativeCodeWeightedJoin NativeCodeScopedTags in
noncomputable def joinFromRegister (z : RegistryCompilerInput) : Input Name :=
  ((fromDense z.1).map liftPublicRow,
    (runtime NativeKernelCompletePacketRuntime.packets NativeCompleteHonestCatalogue.catalogue z).map codeRows,
    [liftPublicLetter (root markerPair z.2 false)])

theorem outputData_exact (p : RawInput) :
    outputData eq es p = NativeCodeWeightedJoin.assemble
      (joinFromRegister (registryInput (countedPrefix eq es p))) := by
  obtain ⟨ha,hb⟩ := registryInput_matches (countedPrefix eq es p)
  unfold outputData fromPaired NativeCodeJoinedEmitter.joined NativeCodeJoinedEmitter.joinInput joinFromRegister
  rw [ha,hb]

#print axioms outputData_polytime
#print axioms outputData_exact
end HaltingLCS.NativeQuadraticJoinedCompiler
