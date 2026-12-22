import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

set_option autoImplicit false
open Filter Topology

namespace HaltingLCS.LiteralTests

/-- No selection of a fixed input is made. As in §4, the witness at
each precision has its own input, dimension and unitary tuple. -/
theorem uniform_separation_iff_no_sequence {W : Type*} (defect : W → ℝ)
    (hn : ∀ w, 0 ≤ defect w) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ w, δ ≤ defect w) ↔
      ¬ ∃ seq : ℕ → W, Tendsto (defect ∘ seq) atTop (𝓝 0) := by
  classical
  constructor
  · rintro ⟨δ, hδ, hb⟩ ⟨seq, ht⟩
    have hf : ∀ᶠ n in atTop, defect (seq n) < δ :=
      ht.eventually (gt_mem_nhds hδ)
    obtain ⟨n, hi⟩ := hf.exists
    exact (not_lt_of_ge (hb (seq n))) hi
  · intro h
    by_contra hnosep
    push Not at hnosep
    have hex (n : ℕ) : ∃ w, defect w < 1 / ((n : ℝ) + 1) :=
      hnosep _ (one_div_pos.mpr (by positivity))
    choose seq hseq using hex
    apply h
    exact ⟨seq, squeeze_zero (fun n => hn (seq n)) (fun n => (hseq n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- A no-sequence lemma along any nontrivial refinement of the tail
filter suffices, in particular along a fixed free ultrafilter. -/
theorem uniform_separation_of_no_refined_sequence {W : Type*} (defect : W → ℝ)
    (hn : ∀ w, 0 ≤ defect w) (u : Filter ℕ) (hu : u ≤ atTop)
    (h : ¬ ∃ seq : ℕ → W, Tendsto (defect ∘ seq) u (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, δ ≤ defect w :=
  (uniform_separation_iff_no_sequence defect hn).mpr (by
    rintro ⟨seq, ht⟩
    exact h ⟨seq, ht.mono_left hu⟩)

end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.uniform_separation_iff_no_sequence
#print axioms HaltingLCS.LiteralTests.uniform_separation_of_no_refined_sequence
