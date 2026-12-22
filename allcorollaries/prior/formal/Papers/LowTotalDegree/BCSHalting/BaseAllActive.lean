module

public import Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler
import Mathlib.Tactic

/-! Every variable in the actual Slofstra output occurs in a supported
incidence. Thus the count in the rounding bound counts precisely the
active variables specified in the manuscript. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseSlofstraCompiler

open Finset BaseGame

variable {X V C : Type} [DecidableEq V] [DecidableEq C]

theorem nice_all_active [Nonempty V] (D : Layout X V) (c : C → Conjugacy V) (j : NiceVar V C) :
    ∃ x, j ∈ (niceLayout D c).support x := by
  cases j with
  | old j => exact ⟨.inr (.inl j), by simp [niceLayout, adjoin, niceExtra, Triple.support]⟩
  | y j => exact ⟨.inr (.inl j), by simp [niceLayout, adjoin, niceExtra, Triple.support]⟩
  | z j => exact ⟨.inr (.inl j), by simp [niceLayout, adjoin, niceExtra, Triple.support]⟩
  | w j => exact ⟨.inr (.inr (.inl j)), by simp [niceLayout, adjoin, niceExtra, Triple.support]⟩
  | f =>
    obtain ⟨j⟩ := ‹Nonempty V›
    exact ⟨.inr (.inr (.inl j)), by simp [niceLayout, adjoin, niceExtra, Triple.support]⟩
  | cross k =>
    exact ⟨.inr (.inr (.inr k)), by simp [niceLayout, adjoin, niceExtra, Triple.support]⟩

set_option maxHeartbeats 600000 in
-- Numeral projections of all seven ancilla rows.
theorem six_aux_active (D : Layout X V) (c : C → Conjugacy V) (k : C) (j : Fin 7) :
    ∃ x, SixVar.aux k j ∈ (sixLayout D c).support x := by
  fin_cases j
  · exact ⟨.inr (k, 0), by simp [sixLayout, adjoin, sixExtra, sixTriple, Triple.support]⟩
  · exact ⟨.inr (k, 0), by simp [sixLayout, adjoin, sixExtra, sixTriple, Triple.support]⟩
  · exact ⟨.inr (k, 1), by simp [sixLayout, adjoin, sixExtra, sixTriple, Triple.support]⟩
  · exact ⟨.inr (k, 2), by simp [sixLayout, adjoin, sixExtra, sixTriple, Triple.support]⟩
  · exact ⟨.inr (k, 2), by simp [sixLayout, adjoin, sixExtra, sixTriple, Triple.support]⟩
  · exact ⟨.inr (k, 3), by simp [sixLayout, adjoin, sixExtra, sixTriple, Triple.support]⟩
  · exact ⟨.inr (k, 4), by simp [sixLayout, adjoin, sixExtra, sixTriple, Triple.support]⟩

theorem compiled_all_active [Nonempty V] (D : Layout X V) (c : C → Conjugacy V)
    (j : FinalVar V C) : ∃ x, j ∈ (compile D c).support x := by
  cases j with
  | old j =>
    obtain ⟨x, hx⟩ := nice_all_active D c j
    exact ⟨.inl x, Finset.mem_map_of_mem sixOld hx⟩
  | aux k j => exact six_aux_active (niceLayout D c) (niceConjugacy c) k j

end Papers.LowTotalDegree.BCSHalting.BaseSlofstraCompiler
