import NativeRevisionOperatorMetric
import ConcreteBaseLayout

/-! Generic exact row-defect transport against active-name support
correspondence; independent of the quadratic or older presentation. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionOperator
open Papers.LowTotalDegree.BCSHalting BaseRestrictionGap
open ConcreteBaseLayout ExplicitCompiler
open scoped BigOperators
noncomputable section
variable {Y V d : Type} [Fintype Y] [Fintype V] [DecidableEq V]
variable [Fintype d] [DecidableEq d] [Nonempty d]
variable (D : BaseGame.Layout Y V)
variable (rows : Array BaseRow) (B : ℕ) (fit : Fits rows B) (sorted : Sorted rows)
variable (e : Fin rows.size ≃ Y) (name : Fin B ↪ V)
variable (hs : ∀ i, ((layout rows B fit sorted).support i).map name = D.support (e i))
variable (hb : ∀ i, (layout rows B fit sorted).rhs i = D.rhs (e i))

def extendReflections (Z : Fin B → U d) (v : V) : U d :=
  if h : v ∈ Set.range name then Z (Classical.choose h) else 1

theorem extendReflections_image (Z : Fin B → U d) (v : Fin B) :
    extendReflections B name Z (name v) = Z v := by
  unfold extendReflections
  rw [dite_eq_left (Set.mem_range_self v)]
  congr 1
  exact name.injective (Classical.choose_spec (Set.mem_range_self v))

theorem extendReflections_involutive (Z : Fin B → U d) (hZ : ∀ v, Z v * Z v = 1)
    (v : V) : extendReflections B name Z v * extendReflections B name Z v = 1 := by
  unfold extendReflections
  split
  · exact hZ _
  · simp

def transportedSlots (t : Y) : Fin 3 ≃ {j // j ∈ D.support t} := by
  let i := e.symm t
  have hs' : ((layout rows B fit sorted).support i).map name = D.support t := by
    simpa [i] using hs i
  let f (j : Fin 3) : {j // j ∈ D.support t} :=
    ⟨name (varAt rows B fit i j), by
      rw [← hs']
      exact Finset.mem_map.mpr ⟨_, Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro j k h
    exact (rowEmbedding rows B fit sorted i).injective
      (name.injective (congrArg Subtype.val h))
  · intro z
    have hz : z.val ∈ ((layout rows B fit sorted).support i).map name := by
      simpa only [hs'] using z.property
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hz
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
    refine ⟨j,Subtype.ext ?_⟩
    exact (congrArg name hj).trans he

theorem transportedSlots_value (t : Y) (j : Fin 3) :
    (transportedSlots D rows B fit sorted e name hs t j).val =
      name (varAt rows B fit (e.symm t) j) := rfl

include hb in
theorem exact_normalized_defect_transport (Z : Fin B → U d) :
    (∑ i : Fin rows.size,
      rowDefect Z (varAt rows B fit i) ((layout rows B fit sorted).rhs i)) / rows.size =
    (∑ t : Y, rowDefect (extendReflections B name Z)
      (fun j => (transportedSlots D rows B fit sorted e name hs t j).val) (D.rhs t)) /
      Fintype.card Y := by
  have heq : (∑ i : Fin rows.size,
      rowDefect Z (varAt rows B fit i) ((layout rows B fit sorted).rhs i)) =
    ∑ t : Y, rowDefect (extendReflections B name Z)
      (fun j => (transportedSlots D rows B fit sorted e name hs t j).val) (D.rhs t) := by
    apply Fintype.sum_equiv e
    intro i
    rw [← hb i]
    unfold rowDefect
    have h₁ (j : Fin 3) : extendReflections B name Z
        (transportedSlots D rows B fit sorted e name hs (e i) j).val =
        Z (varAt rows B fit i j) := by
      rw [transportedSlots_value,Equiv.symm_apply_apply,extendReflections_image]
    simp only [h₁]
  rw [heq]
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin] at hc
  rw [hc]

end
end HaltingLCS.NativeRevisionOperator
#print axioms HaltingLCS.NativeRevisionOperator.exact_normalized_defect_transport
