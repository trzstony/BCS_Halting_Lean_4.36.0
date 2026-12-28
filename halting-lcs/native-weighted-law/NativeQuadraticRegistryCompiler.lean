import NativeQuadraticRegistry
import NativeQuadraticFiveEmission
import NativeWeightedRegistry

set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true

/-! Actual degree-four registry and signed occurrence weights. The same
already-verified generic counting functions operate on the new branch
lists without changing occurrence multiplicities or the adjoined identity. -/
namespace HaltingLCS.NativeQuadraticRegistry
open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeLiteralFiveEmission (Pair manuscriptRank manuscriptRank_gt markerPair manuscriptLayout)
open HaltingLCS.NativeRootRegistry (Registry encRegistry encInput allPairs encPairKey encPairEntry PairLabels)
open HaltingLCS.NativeRootMassArithmetic (WordBranches encBranches LabelRecord encLabelRecord labelWeights labelWeights_polytime)
open HaltingLCS.NativeQuadraticFiveEmission
open HaltingLCS.NativeCoefficientRows (Row)

abbrev RootLaw := Pair × List LabelRecord
abbrev RegistryCompilerInput := DenseInput × Row

def encRootLaw : RootLaw ↪ List Bool := encPair encPairKey (encList encLabelRecord)
def encRegistryCompilerInput : RegistryCompilerInput ↪ List Bool := encPair encDenseInput encBits

noncomputable def literalBranches (q : DenseInput) : WordBranches :=
  let p := prepared q
  (relBranch p, tableBranch manuscriptLayout p, commBranch manuscriptLayout p,
    mulBranch manuscriptLayout p, permBranch manuscriptLayout p)

attribute [local irreducible] manuscriptLayout prepared in
theorem literalBranches_polytime :
    ComputableInPolyTime literalBranches encDenseInput encBranches := by
  have h := prepared_polytime
  exact (relBranch_polytime.comp h).prod
    ((tableBranch_polytime manuscriptLayout |>.comp h).prod
      ((commBranch_polytime manuscriptLayout |>.comp h).prod
        ((mulBranch_polytime manuscriptLayout |>.comp h).prod
          (permBranch_polytime manuscriptLayout |>.comp h))))

noncomputable def literalRegistry (p : RegistryCompilerInput) : Registry :=
  registryFor (allPairs manuscriptRank manuscriptRank_gt) markerPair (p.1.1,p.2,fromDense p.1)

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
      (encPair e encPairEntry) NativeRootMassArithmetic.encLabelInput :=
    (literalBranches_polytime.comp hp.fst').prod hq
  have hk : ComputableInPolyTime
      (fun z : RegistryCompilerInput × (Pair × PairLabels) =>
        (z.2.1,labelWeights (literalBranches z.1.1,z.2.1,z.2.2)))
      (encPair e encPairEntry) encRootLaw :=
    hq.fst'.prod (labelWeights_polytime.comp hb)
  exact mapWithInput literalRegistry_polytime hk

#print axioms literalRootLaws_polytime
end HaltingLCS.NativeQuadraticRegistry
