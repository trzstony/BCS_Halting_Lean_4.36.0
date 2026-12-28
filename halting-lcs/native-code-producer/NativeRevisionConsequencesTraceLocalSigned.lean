import NativeRevisionConsequencesTraceBaseSigned
import NativeRevisionConsequencesTraceGadgetNumericSigned
import HaltingLCSLocalFiniteCompleteness
import HaltingLCSLocalUniform

/-! Preserve signedness through the exact old local finite witness and
the glued/copy-weighted rows. The proof follows the previous
HaltingLCSLocalFiniteCompleteness construction, not an arbitrary matrix
solution or a different output. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4500000
set_option maxSynthPendingDepth 24
namespace HaltingLCS.NativeRevisionConsequencesTraceLocalSigned
open Matrix Finset Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSpectral BaseSlofstraCompiler BaseSlofstraForward
open HaltingGroupWitness (Letter Word value markedRelators)
open HaltingLinearCompiler (WitnessGroup)
open HaltingLCS.LocalWord HaltingLCS.LocalWeighted
open NativeRevisionConsequencesTraceSignedPermutation NativeRevisionConsequencesTraceGadgetSigned
open NativeRevisionConsequencesTraceGadgetNumericSigned
noncomputable section
variable {I K Q : Type} [DecidableEq I] [DecidableEq K]
variable [Group Q] [Finite Q]

/-- Reindex a single finite permutation model before specializing its
underlying finite group. -/
theorem finite_witness_numeric_signed {J T H : Type} [DecidableEq J] [DecidableEq T]
    [Group H] [Fintype H] [DecidableEq H] (rels : T → List J) (x : J → H)
    (hInv : ∀ i, x i * x i = 1) (hRel : ∀ r, HaltingConjugacyWords.eval x (rels r) = 1)
    (j : J) (hMark : x j ≠ 1) :
    ∃ (m : ℕ) (A : Solution (HaltingLinearCompiler.rowLayout rels j) (M m)),
      0 < m ∧ (∀ c, (HaltingLinearCompiler.conjugacy rels j c).Holds A.val) ∧
        ∀ v, SignedPermutation (A.val v) := by
  classical
  obtain ⟨A, hA,hSigned⟩ := NativeRevisionConsequencesTraceBaseSigned.finiteWitness_linearSolution_signed rels x hInv hRel j hMark
  let m := Fintype.card (WitnessGroup H)
  let F := Matrix.reindexRingEquiv ℂ (Fintype.equivFin (WitnessGroup H))
  let A' : Solution (HaltingLinearCompiler.rowLayout rels j) (M m) := A.map F.toRingHom (fun _ => rfl)
  refine ⟨m, A', Fintype.card_pos, ?_,?_⟩
  · intro c
    change F (A.val _) * F (A.val _) * F (A.val _) = F (A.val _)
    rw [← map_mul, ← map_mul, hA c]
  · intro v
    exact reindex_signed _ (hSigned v)

/-- From one common matrix witness, each exact gadget uses the same
doubled original generators after local Slofstra compilation. -/
theorem local_completeness_from_common_matrix_signed (rels : K → Word I) (W : Word I)
    {m : ℕ}
    (A' : Solution (HaltingLinearCompiler.rowLayout (markedRelators rels W)
      (HaltingGroupWitness.j I)) (M m))
    (hA' : ∀ c, (HaltingLinearCompiler.conjugacy (markedRelators rels W)
      (HaltingGroupWitness.j I) c).Holds A'.val)
    (hSigned : ∀ v, SignedPermutation (A'.val v)) :
    ∃ U : Letter I → M (4 * m),
      (∀ k : K ⊕ Unit, ∃ S : OperatorSolution (layout (supportedWord (markedRelators rels W k)))
          (4 * m), (∀ i : Names (markedRelators rels W k),
            S.reflection (publicName (supportedWord (markedRelators rels W k)) i) = U i.val) ∧
              ∀ v, SignedPermutation (S.reflection v)) ∧
      (∃ Z : OperatorSolution LocalMarker.layout (4 * m),
        Z.reflection LocalMarker.publicJ = U (HaltingGroupWitness.j I) ∧
        ∀ v, SignedPermutation (Z.reflection v)) := by
  let R := markedRelators rels W
  let U (i : Letter I) := flattenFour m (double (double (A'.val (.x i))))
  refine ⟨U, ?_, ?_⟩
  · intro k
    let w := supportedWord (R k)
    let _ : DecidableEq (Names (R k)) :=
      inferInstanceAs (DecidableEq {i : Letter I // i ∈ (R k).toFinset})
    let _ : DecidableEq (ConjIdx (Names (R k)) w.length) := inferInstanceAs
      (DecidableEq (Names (R k) ⊕ ((Names (R k) × Bool) ⊕ (Bool × Fin w.length))))
    have hw : w.map Subtype.val = R k := supportedWord_labels _
    let B := localCoreSolution hw A'
    let hB (c : ConjIdx (Names (R k)) w.length) := localCore_conditions hw A' hA' c
    let C := compiledSolution (conditions w) B hB
    let S := C.map (flattenFour m).toRingHom (flattenFour_star m)
    refine ⟨S.asOperatorSolution, ?_,?_⟩
    · intro i
      change flattenFour m (C.val (.old (.old (.x i)))) = _
      rw [show C.val (.old (.old (.x i))) = double (double (B.val (.x i))) from
        compiledSolution_old (conditions w) B hB (.x i)]
      rfl
    · intro v
      change SignedPermutation (flattenFour m (C.val v))
      have hBS : ∀ u, SignedPermutation (B.val u) := by
        intro u
        change SignedPermutation (A'.val (toOldVar hw u))
        exact hSigned _
      exact compiled_numeric_signed (conditions w) B hB hBS v
  · let B := LocalMarker.markerSolution A'
    let hB := LocalMarker.marker_conditions A' hA'
    let C := compiledSolution LocalMarker.markerConjugacy B hB
    let Z := C.map (flattenFour m).toRingHom (flattenFour_star m)
    refine ⟨Z.asOperatorSolution, ?_,?_⟩
    · change flattenFour m (C.val (.old (.old .j))) = _
      rw [show C.val (.old (.old .j)) = double (double (B.val .j)) from
        compiledSolution_old LocalMarker.markerConjugacy B hB .j]
      rfl
    · intro v
      change SignedPermutation (flattenFour m (C.val v))
      have hBS : ∀ markerVar, SignedPermutation (B.val markerVar) := by
        intro markerVar
        cases markerVar <;>
          first | exact hSigned _ | exact (by
            refine ⟨Equiv.refl _,fun _ => false,fun i j => ?_⟩
            by_cases h : i = j <;> simp [B,LocalMarker.markerSolution,
              LocalMarker.markerVal,h,
              NativeRevisionConsequencesTraceSignedPermutation.sign])
      exact compiled_numeric_signed LocalMarker.markerConjugacy B hB hBS v

/-- All local word systems and the marker have positive-dimensional
solutions in the same numerical dimension. The original generator
reflections agree exactly after both Slofstra doublings. This does not
depend on matching gadget sizes. -/
theorem finite_quotient_local_completeness_signed (rels : K → Word I) (W : Word I) (f : I → Q)
    (hRel : ∀ k, value f (rels k) = 1) (hW : value f W ≠ 1) :
    ∃ (m : ℕ) (U : Letter I → M (4 * m)), 0 < m ∧
      (∀ k : K ⊕ Unit, ∃ S : OperatorSolution (layout (supportedWord (markedRelators rels W k)))
          (4 * m), (∀ i : Names (markedRelators rels W k),
            S.reflection (publicName (supportedWord (markedRelators rels W k)) i) = U i.val) ∧
              ∀ v, SignedPermutation (S.reflection v)) ∧
      (∃ Z : OperatorSolution LocalMarker.layout (4 * m),
        Z.reflection LocalMarker.publicJ = U (HaltingGroupWitness.j I) ∧
        ∀ v, SignedPermutation (Z.reflection v)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : DecidableEq Q := Classical.decEq _
  let _ : Fintype (Equiv.Perm (Bool × Q)) := inferInstance
  let _ : DecidableEq (Equiv.Perm (Bool × Q)) := Classical.decEq _
  obtain ⟨x, hx, hxRel, hxMark⟩ := HaltingGroupWitness.finiteWitness_of_group rels W f hRel hW
  obtain ⟨m, A, hm, hA,hSigned⟩ := finite_witness_numeric_signed (markedRelators rels W) x hx hxRel
    (HaltingGroupWitness.j I) hxMark
  obtain ⟨U, hU, hMark⟩ := local_completeness_from_common_matrix_signed rels W A hA hSigned
  exact ⟨m, U, hm, hU, hMark⟩

/-- Signedness is preserved under overlap gluing, including the default
identity assigned to any unused global variable. -/
theorem quotient_operator_solution_signed (rels : K → Word I) (W : Word I) (f : I → Q)
    (hRel : ∀ k, value f (rels k) = 1) (hW : value f W ≠ 1) :
    ∃ m, 0 < m ∧ ∃ A : OperatorSolution (HaltingLCS.LocalWeighted.layout rels W) m,
      ∀ v, SignedPermutation (A.reflection v) := by
  obtain ⟨m,U,hm,hWord,T,hT,hTS⟩ := finite_quotient_local_completeness_signed rels W f hRel hW
  choose S hS hSigned using hWord
  let A := gluedOperatorSolution rels W U S hS T hT
  refine ⟨4*m, by omega,A,?_⟩
  have hfamily : ∀ k (a : localVar rels W k),
      SignedPermutation ((familySolution rels W S T k).val a) := by
    intro k
    rcases k with k | (_ | _)
    · intro a; exact hSigned (.inl k) a
    · intro a; exact hSigned (.inr ()) a
    · intro a; exact hTS a
  intro v
  change SignedPermutation (HaltingLCS.LocalGluing.gluedVal _ _ (familySolution rels W S T) v)
  unfold HaltingLCS.LocalGluing.gluedVal
  split
  · rename_i h
    exact hfamily h.choose.1 h.choose.2
  · refine ⟨Equiv.refl _,fun _ => false,fun i j => ?_⟩
    by_cases h : i = j <;> simp [Matrix.one_apply,h,
      NativeRevisionConsequencesTraceSignedPermutation.sign]

theorem quotient_uniform_operator_solution_signed [Fintype K]
    (rels : K → Word I) (W : Word I) (ν : K → ℚ) (f : I → Q)
    (hRel : ∀ k, value f (rels k) = 1) (hW : value f W ≠ 1) :
    ∃ m, 0 < m ∧ ∃ A : OperatorSolution (uniformLayout rels W ν) m,
      ∀ v, SignedPermutation (A.reflection v) := by
  obtain ⟨m,hm,A,hA⟩ := quotient_operator_solution_signed rels W f hRel hW
  exact ⟨m,hm,HaltingLCS.WeightedRowCopy.operatorSolution
    (n := HaltingLCS.WeightedRowCopy.multiplicity (copyWeight rels W ν)) A,hA⟩
end
end HaltingLCS.NativeRevisionConsequencesTraceLocalSigned
#print axioms HaltingLCS.NativeRevisionConsequencesTraceLocalSigned.quotient_uniform_operator_solution_signed
