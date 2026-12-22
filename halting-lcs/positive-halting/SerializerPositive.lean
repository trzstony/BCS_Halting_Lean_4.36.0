import OperatorTransport

set_option autoImplicit false

/-! Positive transport at the compact serializer boundary. No particular
machine solver, presentation compiler, or future serializer correctness
result is assumed inside the transport. The typed row and variable
correspondence is the only interface between the two base layouts. -/
namespace HaltingLCS.Positive

open ExplicitCompiler ConcreteBaseLayout
open Papers.LowTotalDegree.BCSHalting

noncomputable section

structure PositiveSerializerFidelity {X V : Type} (source : BaseGame.Layout X V)
    (rows : Array BaseRow) (B : ℕ) where
  fit : Fits rows B
  sorted : Sorted rows
  rowAt : Fin rows.size → X
  nameAt : Fin B ↪ V
  support_eq (y : Fin rows.size) :
    ((ConcreteBaseLayout.layout rows B fit sorted).support y).map nameAt =
      source.support (rowAt y)
  rhs_eq (y : Fin rows.size) :
    (ConcreteBaseLayout.layout rows B fit sorted).rhs y = source.rhs (rowAt y)

variable {X V : Type} {source : BaseGame.Layout X V}
variable {rows : Array BaseRow} {B : ℕ} (F : PositiveSerializerFidelity source rows B)

def serializerOperator {m : ℕ} (A : BaseGame.OperatorSolution source m) :
    BaseGame.OperatorSolution (ConcreteBaseLayout.layout rows B F.fit F.sorted) m :=
  renameOperator source _ F.rowAt F.nameAt F.support_eq F.rhs_eq A

variable [Nonempty (Fin rows.size)]

def serializerLiteralOperator (k : ℕ) {m : ℕ} (A : BaseGame.OperatorSolution source m) :
    LiteralSolution (emit rows k) (m ^ k) :=
  literalSolution rows B F.fit F.sorted k (serializerOperator F A)

theorem serializer_literal_solution_of_base_operator (F : PositiveSerializerFidelity source rows B) (k : ℕ)
    (h : ∃ m, 0 < m ∧ Nonempty (BaseGame.OperatorSolution source m)) :
    ∃ d, 0 < d ∧ Nonempty (LiteralSolution (emit rows k) d) := by
  obtain ⟨m,hm,⟨A⟩⟩ := h
  exact ⟨m ^ k, Nat.pow_pos hm, ⟨serializerLiteralOperator F k A⟩⟩

/-- State the positive result about the literal output list of a native
serializer whenever that output list has been identified with the checked
compact emitter's array-level output, preserving occurrence order. -/
theorem serializer_literal_solution_of_exact_output (F : PositiveSerializerFidelity source rows B) (k : ℕ)
    (output : List FinalRow) (houtput : output = emit rows k)
    (h : ∃ m, 0 < m ∧ Nonempty (BaseGame.OperatorSolution source m)) :
    ∃ d, 0 < d ∧ Nonempty (LiteralSolution output d) := by
  subst output
  exact serializer_literal_solution_of_base_operator F k h

private theorem existsFinThree (p : Fin 3 → Prop) :
    (∃ j, p j) ↔ p 0 ∨ p 1 ∨ p 2 := by
  constructor
  · rintro ⟨j,hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  · rintro (h | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

/-- The input array's exact support may be certified before sorting the
three entries in every row. Sorting neither changes the occurrence
index nor the matched support or RHS. -/
def serializerFidelity_of_raw {X V : Type} (source : BaseGame.Layout X V)
    (raw : Array BaseRow) (B : ℕ)
    (fit : Fits raw B) (distinct : ∀ j : ℕ, j < raw.size → (raw.getD j default).Distinct)
    (rowAt : Fin raw.size → X) (nameAt : Fin B ↪ V)
    (hSupport : ∀ x, ((Finset.univ.image (varAt raw B fit x)).map nameAt) =
      source.support (rowAt x))
    (hRhs : ∀ x, (raw.getD x.val default).rhs = source.rhs (rowAt x)) :
    PositiveSerializerFidelity source (SortedBaseRows.sortAll raw) B := by
  classical
  let sorted := SortedBaseRows.sortAll raw
  let fs := sortAll_fits raw B fit
  let ss := sortAll_sorted raw distinct
  let e := Fin.cast (SortedBaseRows.sortAll_size raw)
  have memRaw (x : Fin raw.size) (j : Fin B) :
      j ∈ Finset.univ.image (varAt raw B fit x) ↔
        SortedBaseRows.mentions (raw.getD x.val default) j.val := by
    rw [Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    rw [existsFinThree]
    simp [varAt, boardVar, SortedBaseRows.mentions, Fin.ext_iff, eq_comm]
  have memSorted (x : Fin sorted.size) (j : Fin B) :
      j ∈ (ConcreteBaseLayout.layout sorted B fs ss).support x ↔
        SortedBaseRows.mentions (sorted.getD x.val default) j.val := by
    change j ∈ Finset.univ.map (rowEmbedding sorted B fs ss x) ↔ _
    rw [Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    rw [existsFinThree]
    simp [rowEmbedding, varAt, boardVar, SortedBaseRows.mentions, Fin.ext_iff, eq_comm]
  refine ⟨fs,ss,rowAt ∘ e,nameAt,?_,?_⟩
  · intro x
    have h : (ConcreteBaseLayout.layout sorted B fs ss).support x =
        Finset.univ.image (varAt raw B fit (e x)) := by
      ext j
      rw [memSorted, memRaw]
      change SortedBaseRows.mentions ((SortedBaseRows.sortAll raw).getD x.val default) j.val ↔ _
      rw [sortAll_getD, SortedBaseRows.sortRow_mentions]
      rfl
    rw [h]
    exact hSupport (e x)
  · intro x
    change ((SortedBaseRows.sortAll raw).getD x.val default).rhs = source.rhs (rowAt (e x))
    rw [sortAll_getD, SortedBaseRows.sortRow_rhs]
    exact hRhs (e x)

end
end HaltingLCS.Positive

#print axioms HaltingLCS.Positive.serializerOperator
#print axioms HaltingLCS.Positive.serializerLiteralOperator
#print axioms HaltingLCS.Positive.serializer_literal_solution_of_exact_output
#print axioms HaltingLCS.Positive.serializerFidelity_of_raw
