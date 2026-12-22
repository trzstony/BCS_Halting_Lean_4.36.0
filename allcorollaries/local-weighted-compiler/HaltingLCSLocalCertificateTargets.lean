import HaltingLCSLocalCertificates
import HaltingLCSLocalMarkerReverse

/-! The actual word and marker consequences have finite symbolic
certificates over the four relations of each of the actual local rows. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

namespace HaltingLCS.LocalCertificates

open Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSlofstraReverse LocalWeighted LocalWord
open BaseNormalClosureCertificate (Letter)
open HaltingGroupWitness (Word)

variable {I R : Type} [DecidableEq I] (rels : R → Word I) (W : Word I)

def wordTarget (k : R ⊕ Unit) : F (WordVar rels W k) :=
  HaltingConjugacyWords.eval
    (fun i => gen (publicName (supportedWord (rewritten rels W k)) i))
    (supportedWord (rewritten rels W k))

theorem wordTarget_evaluation {G : Type} [Group G] (k : R ⊕ Unit)
    (A : Model (LocalWord.layout (supportedWord (rewritten rels W k))) G) :
    modelEval (LocalWord.layout (supportedWord (rewritten rels W k))) A
      (wordTarget rels W k) = 1 := by
  have mapEval (l : List (Names (rewritten rels W k))) :
      modelEval _ A (HaltingConjugacyWords.eval
        (fun i => gen (publicName (supportedWord (rewritten rels W k)) i)) l) =
      HaltingConjugacyWords.eval
        (fun i => A.val (publicName (supportedWord (rewritten rels W k)) i)) l := by
    induction l with
    | nil => simp [HaltingConjugacyWords.eval_nil]
    | cons a l ih =>
      simpa only [HaltingConjugacyWords.eval_cons, map_mul, modelEval, gen,
        FreeGroup.lift_apply_of, Option.elim_some] using
        (congrArg (A.val (publicName _ a) * ·) ih)
  exact (mapEval _).trans (compiled_word A)

theorem word_certificate (k : R ⊕ Unit)
    (L : ∀ x : WordRow rels W k,
      Fin 3 ≃ {v // v ∈ (LocalWord.layout (supportedWord (rewritten rels W k))).support x}) :
    ∃ cert : List (Letter (F (WordVar rels W k)) (Relator (WordVar rels W k) (WordRow rels W k))),
      BaseNormalClosureCertificate.eval (relator _ L) cert = wordTarget rels W k := by
  letI : DecidableEq (WordVar rels W k) := by
    rcases k with k | b
    · exact localVarDecEq rels W (.inl k)
    · cases b
      exact localVarDecEq rels W (.inr false)
  apply certificate_of_model
  intro G _ A
  exact wordTarget_evaluation rels W k A

def markerTarget : F MarkerVar :=
  gen LocalMarker.localT * gen LocalMarker.publicJ * (gen LocalMarker.localT)⁻¹ *
    (gen LocalMarker.publicJ * marker)⁻¹

theorem markerTarget_evaluation {G : Type} [Group G] (A : Model LocalMarker.layout G) :
    modelEval LocalMarker.layout A markerTarget = 1 := by
  simp only [markerTarget, map_mul, map_inv, modelEval_gen, modelEval_marker,
    LocalMarker.compiled_sign_flip A, mul_inv_cancel]

theorem marker_certificate (L : ∀ x : MarkerRow,
    Fin 3 ≃ {v // v ∈ LocalMarker.layout.support x}) :
    ∃ cert : List (Letter (F MarkerVar) (Relator MarkerVar MarkerRow)),
      BaseNormalClosureCertificate.eval (relator _ L) cert = markerTarget := by
  apply certificate_of_model
  intro G _ A
  exact markerTarget_evaluation A

end HaltingLCS.LocalCertificates
