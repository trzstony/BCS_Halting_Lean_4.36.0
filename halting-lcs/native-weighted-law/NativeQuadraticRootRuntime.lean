import NativeQuadraticRootReady
import NativeQuadraticRootCode
import NativeActualRootSelectedProjections
import NativeReadyFourierOccurrences
import NativeReadyFourierProjection

/-! The actual packet runtime and the selected concrete root model, at
any physical registry coefficient width. No degree-sixteen specialization. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace HaltingLCS.NativeQuadraticRootRuntime
open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeQuadraticRowRegistry NativeQuadraticAnalytic
open NativeActualRootSelectedModel (outerSelection innerSelection)
open NativeActualRootSelectedProjections
open NativeRootKernelChecks (labels compileInput)
open NativeCompleteHonestCatalogue (data emit)
open NativeGeneralComparison (readyCatalogueLengths)
open NativeActualPairedRootCode (FourierOccurrences packetLabels pairedInputTag extraInput rawGenerator_injective)
open NativeCodeJoinedEmitter (RootPacket)
open NativeCodeScopedTags (Raw identify)
open NativeRootRegistry (pairCode)
open LiteralTests (Root)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : RowRegistry T r hr) (q : Root r hr)
local notation "X" => rootInput R q
local notation "ms" => fractions R q
local notation "m" => μroot R q
local notation "hm" => fractions_exact R q
local notation "hwgt" => fractions_mass R q
local notation "hn" => labels_pos R q
local notation "hw" => label_width R q
local notation "hp" => fun j => (fraction_pos R q j).1
local notation "hd" => fun j => (fraction_pos R q j).2
local notation "ps" => NativeKernelCompletePacketRuntime.packets (compileInput X)
local notation "C" => rootModel R q
local notation "U" => installation R q C

def rawPacket : RootPacket := NativeRootPacketWiring.packet
  NativeKernelCompletePacketRuntime.packets NativeCompleteHonestCatalogue.catalogue
    ((rowPairRegistry R).dim,pairCode q,R.rows q)

def scope := (rawPacket R q).1
def rootPacket : RootPacket := NativeReadyFourierOccurrences.packet (scope R q) (data X) ps

theorem packet_exact : rootPacket R q = rawPacket R q := rfl

def fallback : Fin (emit (data X)).1.length :=
  (designatedOrdinal X ms hm hp (m).support_nonempty.choose).cast (readyCatalogueLengths (data X))

def occurrences : FourierOccurrences (rootPacket R q) :=
  NativeReadyFourierOccurrences.occurrences (scope R q) (data X) ps
    (fallback R q) (NativeQuadraticRootReady.extra_nonempty R q)
    (NativeQuadraticRootReady.cover R q (outerSelection X) (innerSelection X ms))
    (NativeQuadraticRootReady.positive R q (outerSelection X) (innerSelection X ms))
    (ticketTotal X ms m hm hwgt hn hp)

def physChart : Generator (packetLabels (rootPacket R q)) ≃ (C).Gen :=
  genEquiv X ms m hm hwgt hn hw hp hd

theorem physLaw :
    (C).relatorLaw = ((occurrences R q).completed (rootPacket R q)).map
      (List.map (fun a => (physChart R q a.1,a.2))) := by
  have h := relatorLaw X ms m hm hwgt hn hw hp hd
  have hF := NativeReadyFourierOccurrences.completed_eq
    (scope R q) (data X) ps (fallback R q)
    (NativeQuadraticRootReady.extra_nonempty R q)
    (NativeQuadraticRootReady.cover R q (outerSelection X) (innerSelection X ms))
    (NativeQuadraticRootReady.positive R q (outerSelection X) (innerSelection X ms))
    (ticketTotal X ms m hm hwgt hn hp)
  exact h.trans (congrArg (fun L => L.map (NativeGeneralComparison.renameWord (physChart R q))) hF).symm

def chart : Generator (packetLabels (rootPacket R q)) ≃ CodeGen (installModels R (actualModels R)) q :=
  (physChart R q).trans (U).toGen

theorem chartLaw :
    ((installModels R (actualModels R)).presentation q).relatorLaw =
      ((occurrences R q).completed (rootPacket R q)).map
        (List.map (fun a => (chart R q a.1,a.2))) := by
  change (U).model.relatorLaw = _
  rw [(U).law,physLaw,PMF.map_comp]
  apply congrArg (fun f => ((occurrences R q).completed (rootPacket R q)).map f)
  funext w
  simp only [Function.comp_apply,List.map_map]
  rfl

section
attribute [local irreducible] NativeCompleteHonestCatalogue.data NativeCompleteHonestCatalogue.emit
  NativeKernelCompletePacketRuntime.packets NativeRootKernelChecks.compileInput
  NativeActualRootSelectedModel.model NativeActualRootSelectedProjections.genEquiv
  rootInput fractions μroot

theorem chartName (i : Fin ((rowPairRegistry R).width q)) :
    NativeCodeExtras.genOf (extraInput (rootPacket R q))
      ((chart R q).symm (codeDesignated (installModels R (actualModels R)) q i)) =
      identify ((rootPacket R q).2.1,pairedInputTag i.val) := by
  change NativeCodeExtras.genOf (extraInput (rootPacket R q))
      ((chart R q).symm ((U).model.designated i)) = _
  rw [← (U).designated i]
  change NativeCodeExtras.genOf (emit (data X)).2
     ((physChart R q).symm ((U).toGen.symm ((U).toGen ((C).designated (i.cast (labelCount_width R q).symm))))) = _
  rw [Equiv.symm_apply_apply]
  have h := designated_raw X ms m hm hwgt hn hw hp hd
    (i.cast (labelCount_width R q).symm)
  change NativeCodeExtras.genOf (emit (data X)).2
    ((genEquiv X ms m hm hwgt hn hw hp hd).symm
      ((NativeActualRootSelectedModel.model X ms m hm hwgt hn hw hp hd).designated
        (i.cast (labelCount_width R q).symm))) =
    identify ((emit (data X)).1,(true,NativeCVYPackets.bobBitID i.val,[true]))
  exact h
end

def encode : CodeGen (installModels R (actualModels R)) q ↪ Raw :=
  ⟨NativeCodeExtras.genOf (extraInput (rootPacket R q)) ∘ (chart R q).symm,
    (rawGenerator_injective (rootPacket R q)).comp (chart R q).symm.injective⟩

theorem encode_chart (g : Generator (packetLabels (rootPacket R q))) :
    encode R q (chart R q g) = NativeCodeExtras.genOf (extraInput (rootPacket R q)) g := by
  change NativeCodeExtras.genOf (extraInput (rootPacket R q)) ((chart R q).symm (chart R q g)) = _
  rw [Equiv.symm_apply_apply]

#print axioms chartLaw
#print axioms chartName
end
end HaltingLCS.NativeQuadraticRootRuntime
