import HaltingLCSLocalWeightedLayout

/-! Finite quotient witnesses glue to an attained perfect strategy for
the actual weighted local presentation. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 32

namespace HaltingLCS.LocalWeighted

open Papers.LowTotalDegree.BCSHalting Matrix QuantumParallelRepetition
open BaseGame BaseSpectral BaseSlofstraCompiler LocalWord
open HaltingGroupWitness (Word Letter)

noncomputable section

variable {I R Q : Type} [DecidableEq I]
variable (rels : R → Word I) (W : Word I)

def asSolution {X V : Type} {D : Layout X V} {n : ℕ} (S : OperatorSolution D n) :
    Solution D (M n) where
  val := S.reflection
  reflects x := ⟨S.selfAdjoint x, S.involutive x⟩
  rowCommute := S.rowCommute
  rowProduct r := by
    have h := S.rowProduct r
    have eq_sign (b : Bool) : sign b • (1 : M n) = signedOne (M n) b := by
      cases b <;> simp [sign, signedOne]
    exact h.trans (eq_sign (D.rhs r))

variable {n : ℕ} (U : Letter I → M n)
variable (S : ∀ k : R ⊕ Unit, OperatorSolution
    (LocalWord.layout (supportedWord (rewritten rels W k))) n)
variable (hS : ∀ (k : R ⊕ Unit) (i : Names (rewritten rels W k)),
    (S k).reflection (publicName (supportedWord (rewritten rels W k)) i) = U i.val)
variable (T : OperatorSolution LocalMarker.layout n)
variable (hT : T.reflection LocalMarker.publicJ = U (HaltingGroupWitness.j I))

include hS in
theorem wordReflection_agrees (k l : R ⊕ Unit)
    (a : WordVar rels W k) (b : WordVar rels W l)
    (h : wordName rels W k a = wordName rels W l b) :
    (S k).reflection a = (S l).reflection b := by
  by_cases hkl : k = l
  · subst l
    rw [wordName_injective rels W k h]
  · obtain ⟨i, j, hij, rfl, rfl⟩ :=
        (distinct_scope_agreement (w := rewritten rels W) hkl).1 (Sum.inl.inj h)
    rw [hS, hS, hij]

include hS hT in
theorem markerReflection_agrees (k : R ⊕ Unit) (a : WordVar rels W k) (b : MarkerVar)
    (h : wordName rels W k a = markerName rels W b) :
    (S k).reflection a = T.reflection b := by
  obtain ⟨rfl, i, hi, rfl⟩ := word_marker_agreement rels W k a b h
  rw [hS, hT, hi]

def familySolution : (k : R ⊕ Bool) → Solution (localLayout rels W k) (M n)
  | .inl r => asSolution (S (.inl r))
  | .inr false => asSolution (S (.inr ()))
  | .inr true => asSolution T

include hS hT in
theorem familySolution_agrees (k l : R ⊕ Bool)
    (a : localVar rels W k) (b : localVar rels W l)
    (h : localEmbedding rels W k a = localEmbedding rels W l b) :
    (familySolution rels W S T k).val a = (familySolution rels W S T l).val b := by
  rcases k with k | (_ | _) <;> rcases l with l | (_ | _)
  · exact wordReflection_agrees rels W U S hS (.inl k) (.inl l) a b h
  · exact wordReflection_agrees rels W U S hS (.inl k) (.inr ()) a b h
  · exact markerReflection_agrees rels W U S hS T hT (.inl k) a b h
  · exact wordReflection_agrees rels W U S hS (.inr ()) (.inl l) a b h
  · exact wordReflection_agrees rels W U S hS (.inr ()) (.inr ()) a b h
  · exact markerReflection_agrees rels W U S hS T hT (.inr ()) a b h
  · exact (markerReflection_agrees rels W U S hS T hT (.inl l) b a h.symm).symm
  · exact (markerReflection_agrees rels W U S hS T hT (.inr ()) b a h.symm).symm
  · have he : a = b := markerName_injective rels W h
    cases he
    rfl

def gluedOperatorSolution : OperatorSolution (layout rels W) n :=
  (LocalGluing.gluedSolution (localLayout rels W) (localEmbedding rels W)
    (familySolution rels W S T) (familySolution_agrees rels W U S hS T hT)).asOperatorSolution

theorem gluedOperatorSolution_lookup (k : R ⊕ Bool) (a : localVar rels W k) :
    (gluedOperatorSolution rels W U S hS T hT).reflection (localEmbedding rels W k a) =
      (familySolution rels W S T k).val a :=
  LocalGluing.gluedSolution_lookup (localLayout rels W) (localEmbedding rels W)
    (familySolution rels W S T) (familySolution_agrees rels W U S hS T hT) k a

variable [DecidableEq R] [Group Q] [Finite Q]

theorem quotient_operator_solution (f : I → Q)
    (hRel : ∀ k, HaltingGroupWitness.value f (rels k) = 1)
    (hW : HaltingGroupWitness.value f W ≠ 1) :
    ∃ n, 0 < n ∧ Nonempty (OperatorSolution (layout rels W) n) := by
  obtain ⟨m, U, hm, hWord, T, hT⟩ := finite_quotient_local_completeness rels W f hRel hW
  choose S hS using hWord
  exact ⟨4 * m, by omega, ⟨gluedOperatorSolution rels W U S hS T hT⟩⟩


end
end HaltingLCS.LocalWeighted
