import NativeShortHonestCatalogue
import NativeCVYHonestCatalogue
import NativeKernelPacketTable
import NativeCVYDensePackets
import NativeRootAmbientBasis

/-! One ordered question catalogue from the common native ambient
coefficient dual. The CVY branch contributes even Alice and all Bob
questions, and the kernel branch contributes odd Alice questions. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
namespace HaltingLCS.NativeCompleteHonestCatalogue

open Turing.MultiTapeTM ComputableInPolyTime
open NativeLegalViewPackets (CoefficientView encCoefficientView)
open NativeKernelHonestTable (Raw encRaw)
open NativeBinarySelection (eRows)
open NativeCVYHonestCatalogue (encBasisData)
open NativeRootAmbientBasis (basisInputs basisInputs_polytime)
open NativeHonestDualCatalogue (Question encQuestion)
open NativeRootKernelChecks (Input encInput compileInput compileInput_polytime)
open NativeCVYDrawOccurrences (Occurrence encOccurrence)

abbrev Honest := NativeCodeScopedTags.Catalogue × NativeCodeExtras.Input
def encHonest : Honest ↪ List Bool := encPair NativeCodeScopedTags.encCatalogue NativeCodeExtras.encInput

abbrev Ready := (List Raw × List CoefficientView) ×
  ((ℕ × List Occurrence) × List CoefficientView)
def encReady : Ready ↪ List Bool :=
  encPair encBasisData (encPair (encPair encUnary (encList encOccurrence)) (encList encCoefficientView))

def data (x : Input) : Ready :=
  let root := compileInput x
  let outer := NativeKernelPacketTable.outer root
  let short := NativeKernelNestedViews.shortTable outer
  let n := NativeKernelNestedViews.denseNameCount outer
  let μ := NativeKernelPacketTable.cvyMasses (root,short)
  let draws := NativeCVYDensePackets.denseIndexedDraws (n,μ)
  ((basisInputs x,outer.2),((n,draws),short))

attribute [local irreducible] compileInput basisInputs NativeKernelPacketTable.outer
  NativeKernelNestedViews.shortTable NativeKernelNestedViews.denseNameCount
  NativeKernelPacketTable.cvyMasses NativeCVYDensePackets.denseIndexedDraws

theorem data_polytime : ComputableInPolyTime data encInput encReady := by
  have outer := NativeKernelPacketTable.outer_polytime.comp compileInput_polytime
  have short := NativeKernelNestedViews.shortTable_polytime.comp outer
  have n := NativeKernelNestedViews.denseNameCount_unary.comp outer
  have m := NativeKernelPacketTable.cvyMasses_polytime.comp (compileInput_polytime.prod short)
  have d := NativeCVYDensePackets.denseIndexedDraws_polytime.comp (n.prod m)
  exact ((basisInputs_polytime.prod outer.snd').prod ((n.prod d).prod short))

def tables (x : List Raw × List CoefficientView) : List (List Bool) :=
  x.1.map (fun b => NativeNestedHonestTable.fromCoefficientViews (b,x.2))

theorem tables_polytime : ComputableInPolyTime tables encBasisData eRows := by
  let e := fst encBasisData encRaw
  let t := snd encBasisData encRaw
  have hs := (snd (encList encRaw) (encList encCoefficientView)).comp e
  exact mapWithInput (f := fun x b => NativeNestedHonestTable.fromCoefficientViews (b,x.2))
    (fst (encList encRaw) (encList encCoefficientView))
    (NativeNestedHonestTable.fromCoefficientViews_polytime.comp (t.prod hs))

def questions (x : Ready) : List Question :=
  NativeCVYHonestCatalogue.fromDraws (x.1,x.2.1) ++ NativeShortHonestCatalogue.questions
    (x.2.2,tables x.1)

attribute [local irreducible] NativeCVYHonestCatalogue.fromDraws
  NativeShortHonestCatalogue.questions tables

theorem questions_polytime : ComputableInPolyTime questions encReady (encList encQuestion) := by
  have h : ComputableInPolyTime (id : Ready → Ready) encReady encReady := id'
  have h₀ := NativeCVYHonestCatalogue.fromDraws_polytime.comp (h.fst'.prod h.snd'.fst')
  have h₁ := NativeShortHonestCatalogue.questions_polytime.comp (h.snd'.snd'.prod (tables_polytime.comp h.fst'))
  exact listAppend' h₀ h₁

def emit (x : Ready) : Honest := NativeHonestDualCatalogue.produce (x.1.1.length,questions x)

attribute [local irreducible] NativeHonestDualCatalogue.produce questions

theorem emit_polytime : ComputableInPolyTime emit encReady encHonest := by
  let h := fst encBasisData (encPair (encPair encUnary (encList encOccurrence)) (encList encCoefficientView))
  exact NativeHonestDualCatalogue.produce_polytime.comp
    (((length_list encRaw).comp h.fst').prod questions_polytime)

def catalogue : Input → Honest := emit ∘ data

theorem catalogue_polytime : ComputableInPolyTime catalogue encInput encHonest :=
  emit_polytime.comp data_polytime

end HaltingLCS.NativeCompleteHonestCatalogue

#print axioms HaltingLCS.NativeCompleteHonestCatalogue.catalogue_polytime
