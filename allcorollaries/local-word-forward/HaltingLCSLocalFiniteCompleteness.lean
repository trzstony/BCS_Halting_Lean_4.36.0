import HaltingLCSLocalMarkerForward
import HaltingLCSLocalGluing

/-! A finite ordinary quotient gives the simultaneous local positive
witnesses for the word tests and the separate sign-flip tests. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 24

namespace HaltingLCS.LocalWord

open Matrix Finset Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSpectral BaseSlofstraCompiler BaseSlofstraForward
open HaltingGroupWitness (Letter Word value markedRelators)
open HaltingLinearCompiler (WitnessGroup)

noncomputable section

variable {I K Q : Type} [DecidableEq I] [DecidableEq K]
variable [Group Q] [Finite Q]

/-- Reindex a single finite permutation model before specializing its
underlying finite group. -/
theorem finite_witness_numeric {J T H : Type} [DecidableEq J] [DecidableEq T]
    [Group H] [Fintype H] [DecidableEq H] (rels : T → List J) (x : J → H)
    (hInv : ∀ i, x i * x i = 1) (hRel : ∀ r, HaltingConjugacyWords.eval x (rels r) = 1)
    (j : J) (hMark : x j ≠ 1) :
    ∃ (m : ℕ) (A : Solution (HaltingLinearCompiler.rowLayout rels j) (M m)),
      0 < m ∧ ∀ c, (HaltingLinearCompiler.conjugacy rels j c).Holds A.val := by
  classical
  obtain ⟨A, hA⟩ := HaltingLinearCompiler.finiteWitness_linearSolution rels x hInv hRel j hMark
  let m := Fintype.card (WitnessGroup H)
  let F := Matrix.reindexRingEquiv ℂ (Fintype.equivFin (WitnessGroup H))
  let A' : Solution (HaltingLinearCompiler.rowLayout rels j) (M m) := A.map F.toRingHom (fun _ => rfl)
  refine ⟨m, A', Fintype.card_pos, ?_⟩
  intro c
  change F (A.val _) * F (A.val _) * F (A.val _) = F (A.val _)
  rw [← map_mul, ← map_mul, hA c]

/-- From one common matrix witness, each exact gadget uses the same
doubled original generators after local Slofstra compilation. -/
theorem local_completeness_from_common_matrix (rels : K → Word I) (W : Word I)
    {m : ℕ}
    (A' : Solution (HaltingLinearCompiler.rowLayout (markedRelators rels W)
      (HaltingGroupWitness.j I)) (M m))
    (hA' : ∀ c, (HaltingLinearCompiler.conjugacy (markedRelators rels W)
      (HaltingGroupWitness.j I) c).Holds A'.val) :
    ∃ U : Letter I → M (4 * m),
      (∀ k : K ⊕ Unit, ∃ S : OperatorSolution (layout (supportedWord (markedRelators rels W k)))
          (4 * m), ∀ i : Names (markedRelators rels W k),
            S.reflection (publicName (supportedWord (markedRelators rels W k)) i) = U i.val) ∧
      (∃ Z : OperatorSolution LocalMarker.layout (4 * m),
        Z.reflection LocalMarker.publicJ = U (HaltingGroupWitness.j I)) := by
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
    refine ⟨S.asOperatorSolution, ?_⟩
    intro i
    change flattenFour m (C.val (.old (.old (.x i)))) = _
    rw [show C.val (.old (.old (.x i))) = double (double (B.val (.x i))) from
      compiledSolution_old (conditions w) B hB (.x i)]
    rfl
  · let B := LocalMarker.markerSolution A'
    let hB := LocalMarker.marker_conditions A' hA'
    let C := compiledSolution LocalMarker.markerConjugacy B hB
    let Z := C.map (flattenFour m).toRingHom (flattenFour_star m)
    refine ⟨Z.asOperatorSolution, ?_⟩
    change flattenFour m (C.val (.old (.old .j))) = _
    rw [show C.val (.old (.old .j)) = double (double (B.val .j)) from
      compiledSolution_old LocalMarker.markerConjugacy B hB .j]
    rfl

/-- All local word systems and the marker have positive-dimensional
solutions in the same numerical dimension. The original generator
reflections agree exactly after both Slofstra doublings. This does not
depend on matching gadget sizes. -/
theorem finite_quotient_local_completeness (rels : K → Word I) (W : Word I) (f : I → Q)
    (hRel : ∀ k, value f (rels k) = 1) (hW : value f W ≠ 1) :
    ∃ (m : ℕ) (U : Letter I → M (4 * m)), 0 < m ∧
      (∀ k : K ⊕ Unit, ∃ S : OperatorSolution (layout (supportedWord (markedRelators rels W k)))
          (4 * m), ∀ i : Names (markedRelators rels W k),
            S.reflection (publicName (supportedWord (markedRelators rels W k)) i) = U i.val) ∧
      (∃ Z : OperatorSolution LocalMarker.layout (4 * m),
        Z.reflection LocalMarker.publicJ = U (HaltingGroupWitness.j I)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : DecidableEq Q := Classical.decEq _
  let _ : Fintype (Equiv.Perm (Bool × Q)) := inferInstance
  let _ : DecidableEq (Equiv.Perm (Bool × Q)) := Classical.decEq _
  obtain ⟨x, hx, hxRel, hxMark⟩ := HaltingGroupWitness.finiteWitness_of_group rels W f hRel hW
  obtain ⟨m, A, hm, hA⟩ := finite_witness_numeric (markedRelators rels W) x hx hxRel
    (HaltingGroupWitness.j I) hxMark
  obtain ⟨U, hU, hMark⟩ := local_completeness_from_common_matrix rels W A hA
  exact ⟨m, U, hm, hU, hMark⟩

end

end HaltingLCS.LocalWord
