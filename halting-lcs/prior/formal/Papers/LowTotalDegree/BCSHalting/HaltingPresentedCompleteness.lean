module

public import Papers.LowTotalDegree.BCSHalting.HaltingGroupWitness
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-! The ordinary-group witness may be supplied as an actual homomorphism
out of Mathlib's presented quotient. The sign convention of FreeGroup.toWord
is opposite to the compiler's and is translated exactly. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingGroupWitness

open HaltingLinearCompiler BaseGame BaseSlofstraCompiler QuantumParallelRepetition

variable {I K Q : Type}

/-- Convert the canonical reduced word to the compiler's inverse-bit convention. -/
def ofFreeWord [DecidableEq I] (w : FreeGroup I) : Word I :=
  w.toWord.map fun p => (p.1, !p.2)

theorem value_ofFreeWord [DecidableEq I] [Group Q] (f : I → Q) (w : FreeGroup I) :
    value f (ofFreeWord w) = FreeGroup.lift f w := by
  calc
    _ = FreeGroup.lift f (FreeGroup.mk w.toWord) := by
      rw [FreeGroup.lift_mk]
      unfold value HaltingConjugacyWords.eval ofFreeWord
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨i, b⟩ _
      cases b <;> rfl
    _ = _ := by rw [FreeGroup.mk_toWord]

theorem value_presented [DecidableEq I] [Group Q] (s : Set (FreeGroup I))
    (ρ : PresentedGroup s →* Q) (w : FreeGroup I) :
    value (fun i => ρ (PresentedGroup.of i)) (ofFreeWord w) = ρ (PresentedGroup.mk s w) := by
  rw [value_ofFreeWord]
  exact (FreeGroup.lift_unique (ρ.comp (PresentedGroup.mk s)) (fun _ => rfl)).symm

set_option maxSynthPendingDepth 16 in
/-- A finite quotient witnessing the marked word gives an attained perfect
strategy for the actual compiled base game. -/
theorem presentedWitness_exists_perfect [Fintype I] [Fintype K] [DecidableEq I]
    [DecidableEq K] [Group Q] [Finite Q] (R : K → FreeGroup I) (W : FreeGroup I)
    (ρ : PresentedGroup (Set.range R) →* Q) (hW : ρ (PresentedGroup.mk _ W) ≠ 1) :
    let R' := fun k => ofFreeWord (R k)
    let W' := ofFreeWord W
    ∃ T : Strategy
      (game (compile (rowLayout (markedRelators R' W') (j I))
        (conjugacy (markedRelators R' W') (j I)))),
      T.winProbability = 1 := by
  apply groupWitness_exists_perfect _ _ (fun i => ρ (PresentedGroup.of i))
  · intro k
    rw [value_presented]
    have hk : PresentedGroup.mk (Set.range R) (R k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self k))
    rw [hk, map_one]
  · rw [value_presented]
    exact hW

end Papers.LowTotalDegree.BCSHalting.HaltingGroupWitness
