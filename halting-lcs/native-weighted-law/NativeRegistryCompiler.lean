import NativeWeightedRegistry

set_option maxHeartbeats 510000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true

/-! The Section 3 input registry is compiled from the actual five native
branch lists and the separately supplied, degree-sixteen marker. -/

namespace HaltingLCS.NativeRootMassArithmetic

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeLiteralFiveEmission HaltingLCS.NativeRootRegistry
open HaltingLCS.NativeCoefficientRows (Row)

abbrev RootLaw := Pair × List LabelRecord
abbrev RegistryCompilerInput := DenseInput × Row

def encRootLaw : RootLaw ↪ List Bool := encPair encPairKey (encList encLabelRecord)
def encRegistryCompilerInput : RegistryCompilerInput ↪ List Bool :=
  encPair encDenseInput encBits

noncomputable def literalBranches (q : DenseInput) : WordBranches :=
  branches manuscriptLayout (prepared q)

theorem literalBranches_polytime :
    ComputableInPolyTime literalBranches encDenseInput encBranches :=
  (branches_polytime manuscriptLayout).comp prepared_polytime

noncomputable def literalRegistry (p : RegistryCompilerInput) : Registry :=
  registryFor (allPairs manuscriptRank manuscriptRank_gt) markerPair
    (p.1.1,p.2,fromDense p.1)

theorem literalRegistry_polytime :
    ComputableInPolyTime literalRegistry encRegistryCompilerInput encRegistry := by
  have hq := fst encDenseInput encBits
  have hm := snd encDenseInput encBits
  have hc := fromDense_polytime.comp hq
  have b : ComputableInPolyTime
      (fun p : RegistryCompilerInput => (p.1.1,p.2,fromDense p.1))
        encRegistryCompilerInput encInput := hq.fst'.prod (hm.prod hc)
  exact (registryFor_polytime (allPairs manuscriptRank manuscriptRank_gt) markerPair).comp b

noncomputable def literalRootLaws (p : RegistryCompilerInput) : List RootLaw :=
  (literalRegistry p).map (fun q => (q.1, labelWeights (literalBranches p.1,q.1,q.2)))

attribute [local irreducible] literalRegistry literalBranches labelWeights

theorem literalRootLaws_polytime :
    ComputableInPolyTime literalRootLaws encRegistryCompilerInput (encList encRootLaw) := by
  let e := encRegistryCompilerInput
  have hp := fst e encPairEntry
  have hq := snd e encPairEntry
  have hb : ComputableInPolyTime
      (fun z : RegistryCompilerInput × (Pair × PairLabels) =>
        (literalBranches z.1.1,z.2.1,z.2.2))
      (encPair e encPairEntry) encLabelInput :=
    (literalBranches_polytime.comp hp.fst').prod hq
  have hk : ComputableInPolyTime
      (fun z : RegistryCompilerInput × (Pair × PairLabels) =>
        (z.2.1,labelWeights (literalBranches z.1.1,z.2.1,z.2.2)))
      (encPair e encPairEntry) encRootLaw :=
    hq.fst'.prod (labelWeights_polytime.comp hb)
  exact mapWithInput literalRegistry_polytime hk

theorem literalRootLaws_count (p : RegistryCompilerInput) :
    (literalRootLaws p).length =
      Fintype.card (HaltingLCS.LiteralTests.Root manuscriptRank manuscriptRank_gt) := by
  rw [literalRootLaws, List.length_map, literalRegistry, registryFor_allPairs_count]

end HaltingLCS.NativeRootMassArithmetic

#print axioms HaltingLCS.NativeRootMassArithmetic.literalRegistry_polytime
#print axioms HaltingLCS.NativeRootMassArithmetic.literalRootLaws_polytime
#print axioms HaltingLCS.NativeRootMassArithmetic.literalRootLaws_count
