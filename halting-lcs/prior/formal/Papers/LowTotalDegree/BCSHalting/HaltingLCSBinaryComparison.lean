module

public import Papers.LowTotalDegree.BCSHalting.ComparisonFiberGame
import Mathlib.Tactic

/-! Comparison-only soundness for the revised Halting-LCS manuscript.
The three positional name families are the three branches of `Key`.
The binary field and the fixed trace multiplier one require no extra
tests, no spare coordinate, and no random nonzero field element. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryComparison

open Matrix QuantumParallelRepetition AffineGameReuse ComparisonRowSampling
open ComparisonFiberGame
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {k b : ℕ}

/-- The comparison game on row occurrences indexed by the question pair
and two binary masks. Alice receives the row index, never the slot. -/
noncomputable abbrev binaryGame (D : Data X Y k) (b : ℕ) :
    Game (Row X Y (ZMod 2) b k) (Key X Y (ZMod 2) b k)
      SampledComparisonGame.Answer Bool :=
  fiber D (1 : ZMod 2)

omit [Fintype X] [Fintype Y] in
/-- The three variable names on an emitted row are distinct even when
a mask or the affine shift is zero. The family tag recovers the slot. -/
theorem slot_names_injective
    (L : X → Y → Matrix (Fin k) (Fin b) (ZMod 2))
    (a : Row X Y (ZMod 2) b k) :
    Function.Injective (name L a) := by
  intro i j h
  exact (slot_name L (i, a)).symm.trans
    ((congrArg slot h).trans (slot_name L (j, a)))

/-- The trace character in the reusable fiber is the ordinary
binary dot product when the field is the base field itself. -/
theorem rhs_eq_binary_dot (D : Data X Y k) (a : Row X Y (ZMod 2) b k) :
    rhs D (1 : ZMod 2) a =
      decide (D.offset a.1.1 a.1.2 ⬝ᵥ a.2.2 ≠ 0) := by
  simp only [ComparisonFiberGame.rhs, one_smul, Algebra.algebraMap_self_apply,
    comparisonRhs, Algebra.trace_self_apply]

/-- In the repeated width-three application every compact Alice answer
has width b = 2 * k. The mask shift uses the actual affine matrix:
there are no padding coordinates in this case. -/
theorem paddedLinear_eq_of_uniform_width (D : Data X Y k)
    (hw : ∀ x, D.width x = b) (x : X) (y : Y)
    (i : Fin k) (j : Fin b) :
    AffineGameReuse.paddedLinear (F := ZMod 2) D x y i j =
      D.linear x y i (Fin.cast (hw x).symm j) := by
  have hj : j.val < D.width x := by simpa only [hw x] using j.isLt
  simp only [AffineGameReuse.paddedLinear, dite_eq_left hj, Algebra.algebraMap_self_apply]
  congr 1

-- Same scalar cut as ExactComparisonGap.comparison_lt, stated in
-- correlation coordinates so that this module imports no old verifier.
private theorem correlation_lt_cut (u τ : ℝ) (hτ : τ ≤ 1 / 1000)
    (hq : 2455 * u ^ 2 + 3267 * u - 4378 ≤ 1920 * τ) : u < 827 / 1000 := by
  by_contra! hu
  have hmul := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u + 827 / 1000 by linarith)
  nlinarith only [hmul, hu, hq, hτ]

/-- Soundness for the comparison game alone. This reuses the conditional
least-squares and Fourier moment calculation on the single binary fiber,
rather than upper-bounding the different December 17 mixed verifier. -/
theorem value_le_9135 (D : Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (hbase : entangledValue (asGame D hb) ≤ 1 / 1000000) :
    entangledValue (binaryGame D b) ≤ 9135 / 10000 := by
  unfold entangledValue
  by_cases hn : (Set.range (Strategy.winProbability (G := binaryGame D b))).Nonempty
  · apply csSup_le hn
    rintro _ ⟨S, rfl⟩
    obtain ⟨T, hT, hl, hST⟩ :=
      SampledComparisonGame.exists_legal_projective _ _ _ _ _ _ _ S
    have hq := (fiber_legal_comparison D hb (r := (1 : ZMod 2)) (by decide) T hT hl).2
    have hτ : √(entangledValue (asGame D hb)) ≤ 1 / 1000 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by norm_num at hbase ⊢; exact hbase⟩
    have hu := correlation_lt_cut _ _ hτ hq
    exact hST.trans (by linarith only [hu])
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    norm_num

end Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryComparison
