import NativeNumericOccurrenceProof
import NativeAssembleSupport
import NativeSemanticJoinLaw

/-! Obtain the exact probability and coverage certificate for the whole
numeric list by verifying the literal branch and one pair of sublists
per root. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.NativeCodeWeightedJoin
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeBasisParametricFive (Trial weight)
open scoped BigOperators

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T r hr marks)
local notation "D" => A.registry
local notation "B" => A.bases

variable {Name : Type}
variable (e : Function.Embedding (JointName A.registry) Name)
variable (p : Input Name)

def SentWord (x : NativeCodeWeightedJoin.Word Name) : Prop :=
  ∃ a : JointTicket D B, renameWord e (jointWord D B A.literal a) = x

structure NumericComponents where
  roots : Fin p.2.1.length ≃ Root r hr
  literalGood : GoodRows (SentWord A e) p.1
  codeGood : ∀ q ∈ p.2.1, GoodRows (SentWord A e) q.1 ∧ GoodRows (SentWord A e) q.2
  literalMean : ∀ c : NativeCodeWeightedJoin.Word Name → ℚ,
    expect c p.1 = ∑ a : Trial B r hr, weight B r hr a *
      c (renameWord e (jointWord D B A.literal (.inl a)))
  codeMean : ∀ (i : Fin p.2.1.length) (c : NativeCodeWeightedJoin.Word Name → ℚ),
    (expect c (p.2.1.get i).1 + expect c (p.2.1.get i).2) / 2 =
      ∑ w : CodeWord D (roots i), additiveWeight D A.rational (roots i) w *
        c (renameWord e (codeWord D (roots i) w))

theorem assembleNumericEvidence (H : NumericComponents A e p) :
    NumericLawEvidence A e (assemble p).1 := by
  have hn : p.2.1.length = Fintype.card (Root r hr) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr H.roots
  have hn' : 0 < p.2.1.length := by
    rw [hn]
    exact Fintype.card_pos_iff.mpr ⟨HaltingLCS.LiteralTests.markerPair r hr⟩
  have hgood := GoodRows.assemble (SentWord A e) p hn' H.literalGood H.codeGood
  refine ⟨fun z hz => (hgood z hz).1,fun z hz => (hgood z hz).2,?_⟩
  intro c
  let c' := c ∘ renameWord e
  change expect c (assemble p).1 =
    ∑ a : JointTicket D B, jointWeight D B A.rational a * c' (jointWord D B A.literal a)
  rw [assemble_expect p c, jointExpectation_components A c', H.literalMean c]
  let term (q : RootLaws Name) :=
    expect c q.1 / (4 * p.2.1.length : ℕ) + expect c q.2 / (4 * p.2.1.length : ℕ)
  have he : (p.2.1.map term).sum = ∑ i : Fin p.2.1.length, term (p.2.1.get i) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map p.2.1 term).symm
  rw [he]
  have hf (i : Fin p.2.1.length) :
      term (p.2.1.get i) =
        (∑ w : CodeWord D (H.roots i), additiveWeight D A.rational (H.roots i) w *
          c' (codeWord D (H.roots i) w)) / (2 * Fintype.card (Root r hr)) := by
    have hc : (expect c (p.2.1.get i).1 + expect c (p.2.1.get i).2) / 2 =
        ∑ w : CodeWord D (H.roots i), additiveWeight D A.rational (H.roots i) w *
          c' (codeWord D (H.roots i) w) := H.codeMean i c
    rw [← hc]
    dsimp only [term]
    simp only [Nat.cast_mul, Nat.cast_ofNat, hn]
    ring
  have hsum :
      (∑ i : Fin p.2.1.length,
        ∑ w : CodeWord D (H.roots i), additiveWeight D A.rational (H.roots i) w *
          c' (codeWord D (H.roots i) w)) =
      ∑ q : Root r hr,
        ∑ w : CodeWord D q, additiveWeight D A.rational q w * c' (codeWord D q w) :=
    Fintype.sum_equiv H.roots _ _ (fun _ => rfl)
  simp only [hf, ← Finset.sum_div, hsum]
  simp only [c', Function.comp_apply]

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.assembleNumericEvidence
