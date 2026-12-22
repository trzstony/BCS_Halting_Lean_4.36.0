import NativeCVYHonestBasisRows
import NativeCVYHonestKeys

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 460000
set_option maxRecDepth 2000

namespace HaltingLCS.NativeCVYHonestCatalogue

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCVYHonestAnswers HaltingLCS.NativeCVYHonestState
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (encOuter)
open HaltingLCS.NativeNestedHonestTable
open HaltingLCS.NativeKernelHonestTable (Raw encRaw)
open HaltingLCS.NativeLegalViewPackets (CoefficientView encCoefficientView)
open NativeKernelPaddedInterpolation (Word Words encWords)

open HaltingLCS.NativeCVYDrawOccurrences (Occurrence encOccurrence)
open HaltingLCS.NativeCVYInventory (maskBudget maskBudget_polytime)

attribute [local irreducible] actualGeom states keys maskBudget

/-- Only the catalogue key list is deduplicated. These are the questions
seen by Alice and Bob on the actual draw occurrences, with their honest
answers computed in the order of the basis. -/
abbrev Build := BasisData × (ℕ × List Occurrence)
def encBuild : Build ↪ List Bool := encPair encBasisData (encPair encUnary (encList encOccurrence))

def prepareBuild (p : Build) : Common × List Key :=
  let g := actualGeom p.2.1
  (((g,maskBudget p.2.1),states p.1), keys (g,p.2.2))

def encPreparedBuild : (Common × List Key) ↪ List Bool := encPair encCommon (encList encKey)
private theorem prepareBuildWith_polytime
    {G A X Y : Type} (eg : G ↪ List Bool) (ea : A ↪ List Bool)
    (ex : X ↪ List Bool) (ey : Y ↪ List Bool)
    {geom : ℕ → G} {bud : ℕ → ℕ} {answers : A → X} {getKeys : G × List Occurrence → List Y}
    (hg : ComputableInPolyTime geom encUnary eg)
    (hb : ComputableInPolyTime bud encUnary encUnary)
    (ha : ComputableInPolyTime answers ea ex)
    (hk : ComputableInPolyTime getKeys (encPair eg (encList encOccurrence)) (encList ey)) :
    ComputableInPolyTime (fun p : A × (ℕ × List Occurrence) =>
      ((((geom p.2.1,bud p.2.1),answers p.1)),getKeys (geom p.2.1,p.2.2)))
      (encPair ea (encPair encUnary (encList encOccurrence)))
      (encPair (encPair (encPair eg encUnary) ex) (encList ey)) := by
  let q := snd ea (encPair encUnary (encList encOccurrence))
  let p := fst ea (encPair encUnary (encList encOccurrence))
  have g := hg.comp q.fst'
  exact ((g.prod (hb.comp q.fst')).prod (ha.comp p)).prod
    (hk.comp (g.prod q.snd'))

theorem prepareBuild_polytime : ComputableInPolyTime prepareBuild encBuild encPreparedBuild :=
  prepareBuildWith_polytime _ _ _ _ actualGeom_polytime maskBudget_polytime states_polytime keys_polytime

def buildQuestions (p : Common × List Key) : List Question :=
  p.2.map (fun k => question (p.1,k))
theorem buildQuestions_polytime :
    ComputableInPolyTime buildQuestions encPreparedBuild (encList encQuestion) := by
  let c := (fst encCommon (encList encKey)).comp (fst encPreparedBuild encKey)
  exact mapWithInput (snd encCommon (encList encKey))
    (question_polytime.comp (c.prod (snd encPreparedBuild encKey)))

def fromDraws : Build → List Question := buildQuestions ∘ prepareBuild
theorem fromDraws_polytime : ComputableInPolyTime fromDraws encBuild (encList encQuestion) :=
  buildQuestions_polytime.comp prepareBuild_polytime

theorem fromDraws_mem (p : Build) (q : Question) :
    q ∈ fromDraws p ↔ ∃ d ∈ p.2.2, ∃ k ∈ drawKeys (actualGeom p.2.1,d),
      question ((prepareBuild p).1,k) = q := by
  simp only [fromDraws,Function.comp_apply,buildQuestions,List.mem_map]
  constructor
  · rintro ⟨k,hk,hq⟩
    obtain ⟨d,hd,hkd⟩ := (keys_mem _ _).mp hk
    exact ⟨d,hd,k,hkd,hq⟩
  · rintro ⟨d,hd,k,hkd,hq⟩
    exact ⟨k,(keys_mem _ _).mpr ⟨d,hd,hkd⟩,hq⟩

end HaltingLCS.NativeCVYHonestCatalogue

#print axioms HaltingLCS.NativeCVYHonestCatalogue.fromDraws_polytime
