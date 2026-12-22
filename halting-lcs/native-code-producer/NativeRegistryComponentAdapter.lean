import NativeActualJoinedInput
import NativeActualRegistryModel
import NativeNumericJoinEvidence

/-! Install exact code certificates in the computed order of the
registry. The list index bijection exists because the native registry
contains each root key exactly once, independent of its sample weights. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeCodeScopedTags (Name)
open HaltingLCS.NativeCodeWeightedJoin
open HaltingLCS.NativeActualRootPackets
open HaltingLCS.NativeCodeJoinedEmitter (codeRows)
open HaltingLCS.NativeRootPacketWiring (packet)
open HaltingLCS.NativeRootMassArithmetic (literalRootLaws)
open HaltingLCS.NativeLiteralBasisBridge (count)
open HaltingLCS.NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeRootRegistry (pairCode)
open HaltingLCS.NativeBasisParametricFive (Trial weight)
open scoped BigOperators

noncomputable section
variable {T : Wang.TileSet} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T manuscriptRank manuscriptRank_gt marks)
variable (e : JointName A.registry ↪ Name)
variable (T) (rs : List Row) (mark : Row) (test : Test) (honest : HonestProducer)

local notation "Z" => ((count T,rs),mark)
local notation "D" => A.registry
local notation "P" => joinFromRegister test honest Z
local notation "R" => Root manuscriptRank manuscriptRank_gt

def codeAt (q : R) : RootLaws Name :=
  codeRows (packet test honest (mark.length,pairCode q,actualRegistryRows T rs mark q))

private theorem joinedRootCount : P.2.1.length = (literalRootLaws Z).length :=
  (congrArg List.length (joinFromRegister_roots test honest Z)).trans (List.length_map _)

def rootsInJoined : Fin P.2.1.length ≃ R :=
  (finCongr (joinedRootCount T rs mark test honest)).trans (rootsOfRegistry T rs mark)

theorem root_block_at (i : Fin P.2.1.length) :
    P.2.1.get i = codeAt T rs mark test honest (rootsInJoined T rs mark test honest i) := by
  have ht := joinFromRegister_roots test honest Z
  let j : Fin (literalRootLaws Z).length := i.cast (joinedRootCount T rs mark test honest)
  have hj : P.2.1.get i =
      codeRows (packet test honest (mark.length,(literalRootLaws Z).get j)) := by
    rw [List.get_of_eq ht]
    simp only [List.get_eq_getElem,List.getElem_map]
    rfl
  have hr : rootsInJoined T rs mark test honest i = rootsOfRegistry T rs mark j := rfl
  simpa only [codeAt,hr,rootsOfRegistry_at] using hj

def numericComponentsOfRootCertificates
    (hLit : GoodRows (SentWord A e) P.1)
    (hCost : ∀ c : Word Name → ℚ,
      expect c P.1 = ∑ a : Trial A.bases manuscriptRank manuscriptRank_gt,
        weight A.bases manuscriptRank manuscriptRank_gt a *
          c (renameWord e (jointWord D A.bases A.literal (.inl a))))
    (hGood : ∀ q : R, GoodRows (SentWord A e) (codeAt T rs mark test honest q).1 ∧
      GoodRows (SentWord A e) (codeAt T rs mark test honest q).2)
    (hCode : ∀ (q : R) (c : Word Name → ℚ),
      (expect c (codeAt T rs mark test honest q).1 + expect c (codeAt T rs mark test honest q).2) / 2 =
      ∑ w : CodeWord D q, additiveWeight D A.rational q w * c (renameWord e (codeWord D q w))) :
    NumericComponents A e P := by
  refine ⟨rootsInJoined T rs mark test honest,hLit,?_,hCost,?_⟩
  · intro b hb
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    rw [root_block_at T rs mark test honest]
    exact hGood _
  · intro i c
    rw [root_block_at T rs mark test honest]
    exact hCode _ c

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.rootsInJoined
#print axioms HaltingLCS.NativeBasisParametricJoint.root_block_at
#print axioms HaltingLCS.NativeBasisParametricJoint.numericComponentsOfRootCertificates
