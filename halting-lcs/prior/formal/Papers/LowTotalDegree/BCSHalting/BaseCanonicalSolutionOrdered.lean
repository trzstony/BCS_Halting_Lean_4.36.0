module

public import Papers.LowTotalDegree.BCSHalting.BaseSolutionPresentationOrdered
public import Papers.LowTotalDegree.BCSHalting.BaseSlofstraReverse
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic

/-! The exact canonical group model of the actual solution presentation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSolutionPresentationOrdered

open Finset BaseGame BaseStrategyApproximationOrdered BaseSlofstraReverse HaltingConjugacyWords
open BaseRowOrder

variable {X V : Type} [DecidableEq V] {D : Layout X V} (O : Order D)

abbrev SolutionGroup := PresentedGroup (Set.range (relator D O))

abbrev q : FreeGroup (Gen V) →* SolutionGroup O := PresentedGroup.mk _

theorem q_relator (k : checkIdx D) : q O (relator D O k) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self k))

theorem q_genWord (w : List V) :
    q O (genWord w) = eval (fun j => q O (FreeGroup.of (.inl j))) w := by
  induction w with
  | nil => exact map_one _
  | cons j w ih =>
    change q O (FreeGroup.of (.inl j) * genWord w) =
      q O (FreeGroup.of (.inl j)) * eval (fun j => q O (FreeGroup.of (.inl j))) w
    rw [map_mul, ih]

theorem canonical_square (g : Gen V) : q O (FreeGroup.of g) * q O (FreeGroup.of g) = 1 := by
  simpa only [relator, map_mul] using q_relator O (.inr (.inl g))

private theorem commute_of_commutator_eq_one {G : Type} [Group G] {a b : G}
    (h : a * b * a⁻¹ * b⁻¹ = 1) : Commute a b := by
  change a * b = b * a
  calc
    _ = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = _ := by rw [h, one_mul]

theorem canonical_central (j : V) :
    Commute (q O (J V)) (q O (FreeGroup.of (.inl j))) :=
  commute_of_commutator_eq_one (by
    simpa only [relator, map_mul, map_inv] using q_relator O (.inr (.inr j)))

theorem canonical_rowCommute (x : X) (j : V) (hj : j ∈ D.support x) (k : V)
    (hk : k ∈ D.support x) :
    Commute (q O (FreeGroup.of (.inl j))) (q O (FreeGroup.of (.inl k))) := by
  by_cases e : j = k
  · subst k
    exact Commute.refl _
  · apply commute_of_commutator_eq_one
    rw [inv_eq_of_mul_eq_one_right (canonical_square O (.inl j)),
      inv_eq_of_mul_eq_one_right (canonical_square O (.inl k))]
    have h := q_relator O (.inl (.inr ⟨(x,j,k), hj, hk, e⟩))
    simpa only [relator, word, sign, Bool.false_eq_true, ↓reduceIte, mul_one, q_genWord,
      map_mul, map_one, eval_cons, eval_nil, mul_assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- The actual quotient of the row and commutator relators is a model
which sends each variable to its own presented generator. -/
def canonicalModel : Model D (SolutionGroup O) where
  val j := q O (FreeGroup.of (.inl j))
  J := q O (J V)
  J_inv := canonical_square O (.inr ())
  central := canonical_central O
  inv j := canonical_square O (.inl j)
  rowCommute := canonical_rowCommute O
  rowProduct x := by
    classical
    rw [Finset.noncommProd_congr (O.toFinset_eq x).symm
      (g := fun j => q O (FreeGroup.of (.inl j))) (fun _ _ => rfl)]
    rw [Finset.noncommProd_toFinset _ _ _ (O.nodup x)]
    have h := q_relator O (.inl (.inl x))
    change q O (genWord (O.letters x) * (if D.rhs x then J V else 1)) = 1 at h
    rw [map_mul, q_genWord] at h
    cases hd : D.rhs x
    · change eval _ (O.letters x) = 1
      simpa only [hd, Bool.false_eq_true, ↓reduceIte, map_one, mul_one] using h
    · change eval _ (O.letters x) = q O (J V)
      apply mul_right_cancel (b := q O (J V))
      rw [canonical_square O (.inr ())]
      simpa only [hd, ↓reduceIte] using h

theorem in_normalClosure_of_q_eq_one {w : FreeGroup (Gen V)} (h : q O w = 1) :
    w ∈ Subgroup.normalClosure (Set.range (relator D O)) :=
  (QuotientGroup.eq_one_iff _).mp h

end Papers.LowTotalDegree.BCSHalting.BaseSolutionPresentationOrdered
