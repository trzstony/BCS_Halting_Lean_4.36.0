import GadgetMassFidelity
import GadgetRelabel

/-! Identify each computed template fibre with the actual marked-relator
layout after decoding its public names. Private numberings are pulled back
through the checked dependent variable equivalence. -/
set_option autoImplicit false

namespace HaltingLCS.NativeLocalTemplates

open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (Letter)
open HaltingLCS.LocalWord
open BaseGame

noncomputable section

variable (q : List (Letter ℕ))

abbrev rawWord := q.map letterCode
abbrev wordPattern := equalityPattern (rawWord q)

def wordCodeEq : Names (wordPattern q) ≃ Names q :=
  supportAlphabetEquivOfCode (wordPattern q) q (fun i => (rawWord q).getD i 0) letterCode
    (equalityPattern_decodes (rawWord q)) (equalityPattern_public_inj (rawWord q))
    letterCode_injective

theorem wordCodeEq_val (i : Names (wordPattern q)) :
    letterCode (wordCodeEq q i).val = (rawWord q).getD i.val 0 :=
  supportAlphabetEquivOfCode_val (wordPattern q) q (fun i => (rawWord q).getD i 0) letterCode
    (equalityPattern_decodes (rawWord q)) (equalityPattern_public_inj (rawWord q))
    letterCode_injective i

theorem wordCodeEq_map :
    (supportedWord (wordPattern q)).map (wordCodeEq q) = supportedWord q :=
  supportedWord_code_map (wordPattern q) q (fun i => (rawWord q).getD i 0) letterCode
    (equalityPattern_decodes (rawWord q)) (equalityPattern_public_inj (rawWord q))
    letterCode_injective

def wordNumericVarEquiv :
    LVar (Names (wordPattern q)) (supportedWord (wordPattern q)).length ≃
      LVar (Names q) (supportedWord q).length :=
  wordVarEquiv (wordCodeEq q) (words_length_eq _ (wordCodeEq_map q))

def wordNumericRowEquiv :
    LRow (Names (wordPattern q)) (supportedWord (wordPattern q)).length ≃
      LRow (Names q) (supportedWord q).length :=
  wordRowEquiv (wordCodeEq q) (words_length_eq _ (wordCodeEq_map q))

def fibreEmbedding (scope : ℕ) :
    LVar (Names (wordPattern q)) (supportedWord (wordPattern q)).length ↪ ℕ :=
  templateEmbedding _ (scope,rawWord q,(1,1)) (equalityPattern_public_inj (rawWord q))

def fibreCode (scope : ℕ) : LVar (Names q) (supportedWord q).length ↪ ℕ :=
  (wordNumericVarEquiv q).symm.toEmbedding.trans (fibreEmbedding q scope)

theorem fibreCode_public (scope : ℕ) (i : Names q) :
    fibreCode q scope (LocalWord.publicName (supportedWord q) i) = publicCode i.val := by
  let j := (wordCodeEq q).symm i
  have hj : wordCodeEq q j = i := (wordCodeEq q).apply_symm_apply i
  have hv : wordNumericVarEquiv q (LocalWord.publicName (supportedWord (wordPattern q)) j) =
      LocalWord.publicName (supportedWord q) i := by
    rw [← hj]
    rfl
  rw [← hv]
  change fibreEmbedding q scope ((wordNumericVarEquiv q).symm
    (wordNumericVarEquiv q (LocalWord.publicName (supportedWord (wordPattern q)) j))) = _
  rw [Equiv.symm_apply_apply]
  change renderName (scope,rawWord q,(1,1))
    (templateRef (wordPattern q) (LocalWord.publicName (supportedWord (wordPattern q)) j)) = _
  simp only [templateRef, readPublic_name, renderName, publicCode]
  rw [← wordCodeEq_val q j, hj]

theorem fibreCode_private (scope : ℕ) (v : LVar (Names q) (supportedWord q).length)
    (hv : readPublic (supportedWord q) v = none) :
    fibreCode q scope v = privateCode scope (wordSlot (wordPattern q) ((wordNumericVarEquiv q).symm v)) := by
  let u := (wordNumericVarEquiv q).symm v
  have he : wordNumericVarEquiv q u = v := (wordNumericVarEquiv q).apply_symm_apply v
  have hn : readPublic (supportedWord (wordPattern q)) u = none := by
    have h := wordVarEquiv_readPublic (wordCodeEq q) (supportedWord (wordPattern q)) (supportedWord q)
      (words_length_eq _ (wordCodeEq_map q)) u
    change readPublic (supportedWord q) (wordNumericVarEquiv q u) = _ at h
    rw [he, hv] at h
    cases hh : readPublic (supportedWord (wordPattern q)) u with
    | none => rfl
    | some i => simp [hh] at h
  change renderName (scope,rawWord q,(1,1)) (templateRef (wordPattern q) u) = _
  simp [templateRef, hn, renderName, u]

theorem render_actual_fibre_support (scope : ℕ) (mass : Weight)
    (r : LRow (Names (wordPattern q)) (supportedWord (wordPattern q)).length) :
    packetVars (renderRow (scope,rawWord q,mass) (templateRow (wordPattern q) r)) =
      ((LocalWord.layout (supportedWord q)).support (wordNumericRowEquiv q r)).map (fibreCode q scope) := by
  have h := wordLayout_natural (wordCodeEq q) (supportedWord (wordPattern q)) (supportedWord q)
    (wordCodeEq_map q) r
  change _ = (LocalWord.layout (supportedWord q)).support (wordNumericRowEquiv q r) at h
  rw [← h, Finset.map_map]
  have he : (wordNumericVarEquiv q).toEmbedding.trans (fibreCode q scope) = fibreEmbedding q scope := by
    ext v
    change fibreEmbedding q scope ((wordNumericVarEquiv q).symm ((wordNumericVarEquiv q) v)) = _
    rw [Equiv.symm_apply_apply]
  change _ = ((LocalWord.layout (supportedWord (wordPattern q))).support r).map
    ((wordNumericVarEquiv q).toEmbedding.trans (fibreCode q scope))
  rw [he]
  exact render_template_support (wordPattern q) (scope,rawWord q,mass)
    (equalityPattern_public_inj (rawWord q)) r

theorem render_actual_fibre_rhs (scope : ℕ) (mass : Weight)
    (r : LRow (Names (wordPattern q)) (supportedWord (wordPattern q)).length) :
    (renderRow (scope,rawWord q,mass) (templateRow (wordPattern q) r)).2.2.2 =
      (LocalWord.layout (supportedWord q)).rhs (wordNumericRowEquiv q r) :=
  (render_template_rhs (wordPattern q) (scope,rawWord q,mass) r).trans
    (wordLayout_rhs_natural (wordCodeEq q) _ _ (words_length_eq _ (wordCodeEq_map q)) r).symm

end
end HaltingLCS.NativeLocalTemplates
