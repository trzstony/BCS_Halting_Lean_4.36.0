module

public import Papers.LowTotalDegree.FriedlSudanDescent
public import Papers.LowTotalDegree.FriedlSudanPlurality
import Mathlib.Tactic

/-! Reduction of the decoding statement to zero-error rigidity and the geometric
self-correction estimate, using the actual legal table and loss. -/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanProof

open Finset EndToEnd TracialSignDecoding

variable {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

omit [Fintype X] [DecidableEq X] [Fintype S] in
private lemma wordDist_eq_card' (s : Finset X) (a b : X → S) :
    wordDist s a b = ((s.filter fun x => a x ≠ b x).card : ℝ) / (s.card : ℝ) := by
  unfold wordDist mismatch
  have he (x : X) : (if a x = b x then (0 : ℝ) else 1) =
      if a x ≠ b x then 1 else 0 := by by_cases h : a x = b x <;> simp [h]
  simp only [he, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- Select the legal answer of least disagreement with the received point word on each block. -/
theorem best_table (C : Finset (X → S)) (hC : C.Nonempty)
    (f : X → S) :
    ∃ g : Finset X → X → S, (∀ b, Legal C b (g b)) ∧
      ∀ b g', Legal C b g' → wordDist b (g b) f ≤ wordDist b g' f := by
  classical
  obtain ⟨p, hp⟩ := hC
  have hex (b : Finset X) : ∃ g, Legal C b g ∧
      ∀ g', Legal C b g' → wordDist b g f ≤ wordDist b g' f := by
    let L := univ.filter (Legal C b)
    have hL : L.Nonempty := ⟨p, mem_filter.mpr ⟨mem_univ _, p, hp, fun _ _ => rfl⟩⟩
    obtain ⟨g, hg, hmin⟩ := exists_min_image L (fun g => wordDist b g f) hL
    exact ⟨g, (mem_filter.mp hg).2, fun u hu => hmin u (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩
  choose g hg hmin using hex
  exact ⟨g, hg, hmin⟩

/-- Least-error legal block table (the optimum is exact, including zero mass blocks). -/
noncomputable def best (C : Finset (X → S)) (hC : C.Nonempty) (f : X → S) :
    Finset X → X → S :=
  (best_table C hC f).choose

/-- Minimum loss of a point word against all legal answers. -/
noncomputable def bestLoss (C : Finset (X → S)) (hC : C.Nonempty) (μ : Finset X → ℝ)
    (f : X → S) : ℝ :=
  loss μ (best C hC f) f

theorem bestLoss_le {C : Finset (X → S)} (hC : C.Nonempty) {μ : Finset X → ℝ}
    (hμ : IsPairLaw μ) (g : Finset X → X → S) (hg : ∀ b, μ b ≠ 0 → Legal C b (g b))
    (f : X → S) :
    bestLoss C hC μ f ≤ loss μ g f := by
  unfold bestLoss loss
  refine sum_le_sum fun b _ => ?_
  by_cases hb : μ b = 0
  · simp [hb]
  · apply mul_le_mul_of_nonneg_left _ (hμ.nonneg _)
    have he := (best_table C hC f).choose_spec.2 b (g b) (hg b hb)
    rw [← wordDist_eq_card', ← wordDist_eq_card']
    exact he

/-- The least-error block table gives a pointwise plurality correction. -/
noncomputable def correct [Nonempty X] (C : Finset (X → S)) (hC : C.Nonempty) (μ : Finset X → ℝ)
    (f : X → S) : X → S := by
  haveI : Nonempty S := by
    let x : X := Classical.arbitrary X
    exact ⟨hC.choose x⟩
  exact (exists_plurality μ (best C hC f)).choose

end Papers.LowTotalDegree.FriedlSudanProof
