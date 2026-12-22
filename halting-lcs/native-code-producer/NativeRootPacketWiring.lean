import NativeRootKernelChecks
import NativeHonestDesignated
import NativeCVYPackets
import NativeCodeJoinedEmitter
import NativeRegistryCompiler

/-! Exact public-root names for the designated bit questions, and the
glue from an ordered root label law to one Fourier packet payload.
Only the two honest/test component functions remain as parameters in
this interface; their executable inputs are constructed from the law. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace HaltingLCS.NativeRootPacketWiring

open Turing.MultiTapeTM ComputableInPolyTime
open NativeRootKernelChecks NativeCodeScopedTags
open NativeHonestDesignated (Origin encOrigin)
open NativeRootMassArithmetic (LabelRecord encLabelRecord)
open NativeLiteralFiveEmission (Pair)
open NativeCodeFourierTickets (Packet encPacket)
open NativeCodeJoinedEmitter (RootPacket encRootPacket)
open NativeRootMassArithmetic (RootLaw encRootLaw)

abbrev Input := ℕ × RootLaw
def encInput : Input ↪ List Bool := encPair encUnary encRootLaw

def rawRoot (x : Input) : NativeRootKernelChecks.Input := (x.1,x.2.2)

theorem rawRoot_polytime : ComputableInPolyTime rawRoot encInput NativeRootKernelChecks.encInput :=
  (fst encUnary encRootLaw).prod (snd encUnary encRootLaw).snd'

def rootChecks (x : Input) : NativeRootKernelChecks.Output := compileInput (rawRoot x)

theorem rootChecks_polytime :
    ComputableInPolyTime rootChecks encInput NativeRootKernelChecks.encOutput :=
  compileInput_polytime.comp rawRoot_polytime

def origin (x : Pair × (LabelRecord × ℕ)) : Origin :=
  (NativeCVYPackets.bobID (.inr (.inr x.2.2)),.inl (x.1.1,x.1.2,x.2.1.1))

theorem origin_polytime : ComputableInPolyTime origin
    (encPair encPairKey (encPair encLabelRecord encUnary)) encOrigin := by
  let e := encPair encLabelRecord encUnary
  have h := fst encPairKey e
  have z := snd encPairKey e
  have hj := NativeCVYPackets.bobBitID_polytime.comp (unary_to_binary.comp z.snd')
  have hp := h.fst'.prod (h.snd'.prod z.fst'.fst')
  exact hj.prod ((sumInl NativeLiteralFiveEmission.encRoot NativeLiteralFiveEmission.encMatrix).comp hp)

def origins (x : RootLaw) : List Origin :=
  x.2.zipIdx.map (fun z => origin (x.1,z))

theorem origins_polytime : ComputableInPolyTime origins encRootLaw (encList encOrigin) := by
  let ez := encPair encLabelRecord encUnary
  have hp := fst encPairKey (encList encLabelRecord)
  have hz := (zipIdx encLabelRecord).comp (snd encPairKey (encList encLabelRecord))
  exact mapWithInput hz (origin_polytime.comp ((hp.comp (fst encRootLaw ez)).prod (snd encRootLaw ez)))

theorem origins_at (x : RootLaw) (j : Fin x.2.length) :
    (origins x)[j.val]'(by simp [origins,j.isLt]) =
      origin (x.1,x.2.get j,j.val) := by simp [origins]

theorem origins_distinct (x : RootLaw) : ((origins x).map Prod.fst).Nodup := by
  have he : (origins x).map Prod.fst =
      List.ofFn (fun i : Fin x.2.length => NativeCVYPackets.bobID (.inr (.inr i.val))) := by
    apply List.ext_getElem (by simp [origins])
    intro j hj hj'
    simp [origins,origin]
  rw [he]
  exact List.nodup_ofFn.mpr (NativeCVYPackets.bobBitID_injective.comp Fin.val_injective)

abbrev Honest := Catalogue × NativeCodeExtras.Input
def encHonest : Honest ↪ List Bool := encPair encCatalogue NativeCodeExtras.encInput

def packet (test : NativeRootKernelChecks.Output → List Packet)
    (honest : NativeRootKernelChecks.Input → Honest) (x : Input) : RootPacket :=
  let p := rootChecks x
  let h := honest (rawRoot x)
  (NativeHonestDesignated.scope (x.2.1,h.1,origins x.2),h.1,h.2,test p)

theorem packet_polytime {test : NativeRootKernelChecks.Output → List Packet}
    {honest : NativeRootKernelChecks.Input → Honest}
    (ht : ComputableInPolyTime test NativeRootKernelChecks.encOutput (encList encPacket))
    (hh : ComputableInPolyTime honest NativeRootKernelChecks.encInput encHonest) :
    ComputableInPolyTime (packet test honest) encInput encRootPacket := by
  have x := snd encUnary encRootLaw
  have ho := hh.comp rawRoot_polytime
  have hs := NativeHonestDesignated.scope_polytime.comp
    (x.fst'.prod (ho.fst'.prod (origins_polytime.comp x)))
  exact hs.prod (ho.fst'.prod (ho.snd'.prod (ht.comp rootChecks_polytime)))

end HaltingLCS.NativeRootPacketWiring

#print axioms HaltingLCS.NativeRootPacketWiring.origins_distinct
#print axioms HaltingLCS.NativeRootPacketWiring.packet_polytime
