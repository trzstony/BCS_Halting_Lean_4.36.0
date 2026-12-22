module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearPresentedRows
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! Finite presentation and centrality of the actual marked solution group. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearPresentationFacts

open NumericWireCode NonhyperlinearWireGroup NonhyperlinearPresentedRows
open NonhyperlinearDiagonal (relators)

private theorem some_mem_rowRelator {r : RowCode} {w : W} {n : ℕ} (hw : w ∈ rowRelators r)
    (hl : some n ∈ w.map Prod.fst) : some n ∈ rowVars r := by
  simp only [rowRelators, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hw
  rcases hw with ((rfl | hc) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · by_cases hb : r.2.2.2.1 <;> simpa [rowProduct, rowVars, hb, J] using hl
  · simp only [rowCommutators, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      simp_all [NonhyperlinearWireGroup.commutator, rowVars] <;> tauto
  · have h' : some n = x := by simpa [square] using hl
    rwa [h']
  · have h' : some n = x := by
      simpa [NonhyperlinearWireGroup.commutator] using hl
    rwa [h']

private theorem support_some_row {L : List RowCode} {n : ℕ}
    (hn : some n ∈ support L) : ∃ r ∈ L, some n ∈ rowVars r := by
  obtain ⟨w, hw, hl⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hn)
  rcases List.mem_cons.mp hw with rfl | hw
  · simp [square] at hl
  · obtain ⟨r, hr, hw⟩ := List.mem_flatMap.mp hw
    exact ⟨r, hr, some_mem_rowRelator hw hl⟩

/-- Both generator set and relator set of the actual emitted solution group are finite. -/
theorem finite_presentation_data (L : List RowCode) :
    Finite (Gen L) ∧ (relators (finiteWords L)).Finite := by
  refine ⟨finite_gen L, ?_⟩
  convert ((finiteWords L).toFinset.finite_toSet.image FreeGroup.mk) using 1
  ext w
  simp [relators]

/-- The distinguished involution belongs to the center of the whole presented group. -/
theorem marked_commutes (L : List RowCode) (g : SolutionGroup L) : Commute (marked L) g := by
  let H := Subgroup.centralizer ({marked L} : Set (SolutionGroup L))
  have hgen (j : Gen L) : PresentedGroup.of j ∈ H := by
    change PresentedGroup.of j ∈ Subgroup.centralizer ({marked L} : Set (SolutionGroup L))
    rw [Subgroup.mem_centralizer_iff]
    intro ji hji
    rw [Set.mem_singleton_iff.mp hji]
    change Commute (marked L) (PresentedGroup.of j)
    rcases j with _ | ⟨n, hn⟩
    · exact Commute.refl _
    · obtain ⟨r, hr, hx⟩ := support_some_row hn
      have h := marked_commute_row hr hx
      simpa [value, restrictGen, hn] using h
  have hg : g ∈ H := PresentedGroup.generated_by _ _ hgen g
  exact Subgroup.mem_centralizer_iff.mp hg _ (Set.mem_singleton _)

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearPresentationFacts
