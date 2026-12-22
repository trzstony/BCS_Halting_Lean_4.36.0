import NativeStandaloneLawSmoothing
import NativeCompleteHonestCatalogue
import NativeKernelCompletePacketRuntime
import NativeCodeJoinedEmitter

/-! The unscoped Section 3 wire emitter for arbitrary ordered coordinate
rows. It emits the two completed-law halves, the original-generator coefficient
label table (basis and prefix labels follow from their tags), and one raw designated generator for every coordinate. There is
no machine instance, root registry, or furnished packet table in the input. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCodeEmitter

open Turing.MultiTapeTM ComputableInPolyTime
open NativeRootKernelChecks (Input encInput labels compileInput)
open NativeCodeScopedTags (Catalogue encCatalogue identify identify_polytime)
open NativeCompleteHonestCatalogue (data emit catalogue catalogue_polytime)
open NativeCodeFourierTickets (forTable)
open NativeCodeJoinedEmitter (identifyRows)
open NativeCVYPackets (bobBitID)
open NativeStandaloneLawSmoothing (smoothInput smoothInput_polytime)

abbrev Output := NativeCodeExtras.Input × List NativeCodeExtras.Gen ×
  List NativeCodeExtras.WordTicket

def encOutput : Output ↪ List Bool :=
  encPair NativeCodeExtras.encInput
    (encPair (encList NativeCodeExtras.encGen) (encList NativeCodeExtras.encWordTicket))

def designatedNames (c : Catalogue) (n : ℕ) : List NativeCodeExtras.Gen :=
  (List.range n).map fun j => identify (c,(true,bobBitID j,[true]))

theorem designatedNames_polytime :
    ComputableInPolyTime (fun p : Catalogue × ℕ => designatedNames p.1 p.2)
      (encPair encCatalogue encUnary) (encList NativeCodeExtras.encGen) := by
  let E := encPair encCatalogue encUnary
  let c := (fst E encUnary).fst'
  let j := snd E encUnary
  have hb := NativeCVYPackets.bobBitID_polytime.comp (unary_to_binary.comp j)
  have htag : ComputableInPolyTime
      (fun p : (Catalogue × ℕ) × ℕ => (true,bobBitID p.2,[true]))
      (encPair E encUnary) NativeCodeFourierWords.encName :=
    (const true).prod (hb.prod (const [true]))
  exact mapWithInput (range.comp (snd encCatalogue encUnary))
    (identify_polytime.comp (c.prod htag))

def positive (x : Input) : Output :=
  let h := catalogue x
  let ps := NativeKernelCompletePacketRuntime.packets (compileInput x)
  let fourier := identifyRows (h.1,forTable ps)
  let extra := NativeCodeExtras.uniform h.2
  (h.2,designatedNames h.1 (labels x).length,
    NativeCodeWeightedJoin.rootBlock (2,fourier,extra))

attribute [local irreducible] catalogue compileInput NativeKernelCompletePacketRuntime.packets
  NativeCodeFourierTickets.forTable identifyRows NativeCodeExtras.uniform
  NativeCodeWeightedJoin.rootBlock designatedNames

theorem positive_polytime : ComputableInPolyTime positive encInput encOutput := by
  have hc := catalogue_polytime
  have hn := (length_list encBits).comp NativeRootKernelChecks.labels_polytime
  have hp := NativeKernelCompletePacketRuntime.packets_polytime.comp
    NativeRootKernelChecks.compileInput_polytime
  have hf := NativeCodeJoinedEmitter.identifyRows_polytime.comp
    (hc.fst'.prod (NativeCodeFourierTickets.forTable_polytime.comp hp))
  have he := NativeCodeExtras.uniform_polytime.comp hc.snd'
  have hd := designatedNames_polytime.comp (hc.fst'.prod hn)
  have ht := (NativeCodeWeightedJoin.rootBlock_polytime NativeCodeExtras.encGen).comp
    ((const 2).prod (hf.prod he))
  exact hc.snd'.prod (hd.prod ht)

def compile (x : Input) : Output := positive (smoothInput x)

theorem compile_polytime : ComputableInPolyTime compile encInput encOutput :=
  positive_polytime.comp smoothInput_polytime

theorem designatedNames_get (c : Catalogue) (n : ℕ) (j : Fin n) :
    (designatedNames c n)[j.val]'(by simp [designatedNames,j.isLt]) =
      identify (c,(true,bobBitID j.val,[true])) := by
  simp [designatedNames]

end HaltingLCS.NativeStandaloneCodeEmitter

#print axioms HaltingLCS.NativeStandaloneCodeEmitter.positive_polytime
#print axioms HaltingLCS.NativeStandaloneCodeEmitter.compile_polytime
#print axioms HaltingLCS.NativeStandaloneCodeEmitter.designatedNames_get
