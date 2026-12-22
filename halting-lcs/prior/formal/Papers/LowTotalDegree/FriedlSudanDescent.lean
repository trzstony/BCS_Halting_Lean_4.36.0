module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite low-error self-correction: the descent and the quantitative telescoping bound
used in the multivariate Friedl–Sudan argument. -/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanProof

open Finset

/-- A halving step that moves at most twice the current error yields a zero-error word
at distance at most four times the initial error. No loss granularity is needed. -/
theorem finite_halving {T : Type*} [Finite T] (L : T → ℝ) (D : T → T → ℝ)
    (h0 : ∀ f, 0 ≤ L f) (hdiag : ∀ f, D f f = 0)
    (htriangle : ∀ f g h, D f h ≤ D f g + D g h) (r : ℝ)
    (hstep : ∀ f, 0 < L f → L f ≤ r → ∃ g, L g ≤ L f / 2 ∧ D f g ≤ 2 * L f)
    (f : T) (hf : L f ≤ r) :
    ∃ g, L g = 0 ∧ D f g ≤ 4 * L f := by
  classical
  let _ := Fintype.ofFinite T
  let rank (f : T) := (univ.filter fun g => L g < L f).card
  have hrank {g f : T} (h : L g < L f) : rank g < rank f := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro a ha
      rw [mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.trans h⟩
    · intro e
      have hg : g ∈ univ.filter fun a => L a < L f := mem_filter.mpr ⟨mem_univ _, h⟩
      rw [← e, mem_filter] at hg
      exact (lt_irrefl _ hg.2)
  have all (n : ℕ) : ∀ f : T, rank f = n → L f ≤ r → ∃ g, L g = 0 ∧ D f g ≤ 4 * L f := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f hn hf
      by_cases hz : L f = 0
      · exact ⟨f, hz, by rw [hdiag, hz, mul_zero]⟩
      · obtain ⟨g, hLg, hfg⟩ := hstep f (lt_of_le_of_ne (h0 f) (Ne.symm hz)) hf
        have hlt : L g < L f := by linarith [lt_of_le_of_ne (h0 f) (Ne.symm hz)]
        obtain ⟨z, hz0, hgz⟩ := ih (rank g) (hn ▸ hrank hlt) g rfl (hlt.le.trans hf)
        exact ⟨z, hz0, (htriangle f g z).trans (by linarith)⟩
  exact all (rank f) f rfl hf

end Papers.LowTotalDegree.FriedlSudanProof
