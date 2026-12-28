import NativeQuadraticJoinedCompiler
import NativeQuadraticRegistryModel
import NativeQuadraticNumericComponents

/-! Install exact code certificates in the computed order of the
registry. The list index bijection exists because the native registry
contains each root key exactly once, independent of its sample weights. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeQuadraticOutputEvidence

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeCodeScopedTags (Name)
open HaltingLCS.NativeCodeWeightedJoin
open HaltingLCS.NativeQuadraticJoinedCompiler
open HaltingLCS.NativeQuadraticRowRegistry
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeCodeJoinedEmitter (codeRows)
open HaltingLCS.NativeRootPacketWiring (packet)
open HaltingLCS.NativeQuadraticRegistry (literalRootLaws)
open HaltingLCS.NativeQuadraticBasisBridge (count)
open HaltingLCS.NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeRootRegistry (pairCode)

open scoped BigOperators

noncomputable section
variable {T : Wang.TileSet} {marks : Finset (Fin T.length)}
variable (A : QuadraticLiteralLaw T manuscriptRank manuscriptRank_gt marks)
variable (e : JointName A.registry ↪ Name)
variable (T) (rs : List Row) (mark : Row) 

local notation "Z" => ((count T,rs),mark)
local notation "D" => A.registry
local notation "P" => joinFromRegister Z
local notation "R" => Root manuscriptRank manuscriptRank_gt

def codeAt (q : R) : RootLaws Name :=
  codeRows (packet NativeKernelCompletePacketRuntime.packets NativeCompleteHonestCatalogue.catalogue (mark.length,pairCode q,actualRegistryRows T rs mark q))

private theorem joinFromRegister_roots (z : NativeQuadraticRegistry.RegistryCompilerInput) :
    (joinFromRegister z).2.1 =
      (literalRootLaws z).map (fun q => codeRows
        (packet NativeKernelCompletePacketRuntime.packets NativeCompleteHonestCatalogue.catalogue (z.2.length,q))) := by
  simp only [joinFromRegister,runtime,List.map_map,Function.comp_def]

private theorem joinedRootCount : P.2.1.length = (literalRootLaws Z).length :=
  (congrArg List.length (joinFromRegister_roots Z)).trans (List.length_map _)

def rootsInJoined : Fin P.2.1.length ≃ R :=
  (finCongr (joinedRootCount T rs mark)).trans (rootsOfRegistry T rs mark)

theorem root_block_at (i : Fin P.2.1.length) :
    P.2.1.get i = codeAt T rs mark (rootsInJoined T rs mark i) := by
  have ht := joinFromRegister_roots Z
  let j : Fin (literalRootLaws Z).length := i.cast (joinedRootCount T rs mark)
  have hj : P.2.1.get i =
      codeRows (packet NativeKernelCompletePacketRuntime.packets NativeCompleteHonestCatalogue.catalogue (mark.length,(literalRootLaws Z).get j)) := by
    rw [List.get_of_eq ht]
    simp only [List.get_eq_getElem,List.getElem_map]
    rfl
  have hr : rootsInJoined T rs mark i = rootsOfRegistry T rs mark j := rfl
  simpa only [codeAt,hr,rootsOfRegistry_at] using hj

def numericComponentsOfRootCertificates
    (hLit : GoodRows (SentWord A e) P.1)
    (hCost : ∀ c : Word Name → ℚ,
      expect c P.1 = ∑ a : Trial A.bases manuscriptRank manuscriptRank_gt,
        weight A.bases manuscriptRank manuscriptRank_gt a *
          c (renameWord e (jointWord D A.bases A.literal (.inl a))))
    (hGood : ∀ q : R, GoodRows (SentWord A e) (codeAt T rs mark q).1 ∧
      GoodRows (SentWord A e) (codeAt T rs mark q).2)
    (hCode : ∀ (q : R) (c : Word Name → ℚ),
      (expect c (codeAt T rs mark q).1 + expect c (codeAt T rs mark q).2) / 2 =
      ∑ w : CodeWord D q, codeWeight D A.rational q w * c (renameWord e (codeWord D q w))) :
    NumericComponents A e P := by
  refine ⟨rootsInJoined T rs mark,hLit,?_,hCost,?_⟩
  · intro b hb
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    rw [root_block_at T rs mark]
    exact hGood _
  · intro i c
    rw [root_block_at T rs mark]
    exact hCode _ c

end
end HaltingLCS.NativeQuadraticOutputEvidence

#print axioms HaltingLCS.NativeQuadraticOutputEvidence.rootsInJoined
#print axioms HaltingLCS.NativeQuadraticOutputEvidence.root_block_at
#print axioms HaltingLCS.NativeQuadraticOutputEvidence.numericComponentsOfRootCertificates
