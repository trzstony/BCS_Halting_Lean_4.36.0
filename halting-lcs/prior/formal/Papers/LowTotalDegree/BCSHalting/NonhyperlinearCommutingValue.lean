module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearMeasurements
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Tactic

/-! The commuting value over arbitrary complex Hilbert spaces and POVMs.
The exact regular commuting PVM embeds into this larger standard model. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearCommutingValue

open QuantumParallelRepetition
open scoped InnerProductSpace BigOperators

universe u

structure POVM (A : Type) [Fintype A] (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  effect : A → H →L[ℂ] H
  nonneg : ∀ a, 0 ≤ effect a
  complete : ∑ a, effect a = 1

structure Strategy (X Y A B : Type) [Fintype A] [Fintype B] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  vector : H
  unit_vector : ‖vector‖ = 1
  alice : X → POVM A H
  bob : Y → POVM B H
  commutation : ∀ x y a b, Commute ((alice x).effect a) ((bob y).effect b)

variable {X Y A B : Type} [Fintype A] [Fintype B] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

def probability (S : Strategy X Y A B H) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (inner ℂ S.vector (((S.alice x).effect a * (S.bob y).effect b) S.vector)).re

theorem probability_nonneg (S : Strategy X Y A B H) (x : X) (y : Y) (a : A) (b : B) :
    0 ≤ probability S x y a b :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Commute.mul_nonneg ((S.alice x).nonneg a) ((S.bob y).nonneg b)
      (S.commutation x y a b))).re_inner_nonneg_right S.vector

omit [CompleteSpace H] in
theorem probability_mass (S : Strategy X Y A B H) (x : X) (y : Y) :
    (∑ a, ∑ b, probability S x y a b) = 1 := by
  have h (a : A) : (∑ b, probability S x y a b) =
      (inner ℂ S.vector ((S.alice x).effect a S.vector)).re := by
    unfold probability
    rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← Finset.mul_sum,
      (S.bob y).complete, mul_one]
  simp_rw [h]
  rw [← Complex.re_sum, ← inner_sum, ← sum_apply, (S.alice x).complete, one_apply_eq_self]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) S.vector).trans (by rw [S.unit_vector, one_pow])

variable [Fintype X] [Fintype Y]

def winProbability (game : Game X Y A B) (S : Strategy X Y A B H) : ℝ :=
  ∑ x, ∑ y, game.questionWeight x y *
    ∑ a, ∑ b, if game.predicate x y a b then probability S x y a b else 0

theorem winProbability_le_one (game : Game X Y A B) (S : Strategy X Y A B H) :
    winProbability game S ≤ 1 := by
  unfold winProbability
  rw [← game.weight_normalized]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  calc
    _ ≤ game.questionWeight x y * ∑ a, ∑ b, probability S x y a b := by
      apply mul_le_mul_of_nonneg_left _ (game.weight_nonneg x y)
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      split
      · exact le_rfl
      · exact probability_nonneg S x y a b
    _ = _ := by rw [probability_mass, mul_one]

/-- The supremum over all Hilbert spaces in the chosen universe, including
all separable Hilbert spaces in the project universe. -/
def commutingValue (game : Game X Y A B) : ℝ :=
  sSup {p | ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (S : Strategy X Y A B K), winProbability game S = p}

namespace Regular

open NonhyperlinearRegular NonhyperlinearMeasurements

def toPOVM {G : Type} (P : PVM A G) : POVM A (Hilbert G) where
  effect := P.effect
  nonneg a := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (.of_isStarProjection ⟨(P.projection a).idempotent, (P.projection a).selfAdjoint⟩)
  complete := P.complete

def toStrategy {G : Type} (S : NonhyperlinearMeasurements.Strategy X Y A B G) :
    Strategy X Y A B (Hilbert G) :=
  ⟨S.vector, S.unit_vector, fun x => toPOVM (S.alice x),
    fun y => toPOVM (S.bob y), S.commutation⟩

theorem winProbability_eq {G : Type} (game : Game X Y A B)
    (S : NonhyperlinearMeasurements.Strategy X Y A B G) :
    winProbability game (toStrategy S) = NonhyperlinearMeasurements.winProbability game S := by
  unfold winProbability NonhyperlinearMeasurements.winProbability
  simp_rw [probability_eq_born S]
  rfl

end Regular

theorem commutingValue_eq_one_of_perfect {G : Type} (game : Game X Y A B)
    (S : NonhyperlinearMeasurements.Strategy X Y A B G)
    (h : NonhyperlinearMeasurements.winProbability game S = 1) :
    commutingValue.{0} game = 1 := by
  unfold commutingValue
  let scores : Set ℝ := {p | ∃ (K : Type) (_ : NormedAddCommGroup K)
    (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (S : Strategy X Y A B K),
      winProbability game S = p}
  have hOne : 1 ∈ scores := ⟨NonhyperlinearRegular.Hilbert G, inferInstance, inferInstance,
    inferInstance, Regular.toStrategy S, (Regular.winProbability_eq game S).trans h⟩
  have hUpper : 1 ∈ upperBounds scores := by
    rintro p ⟨K, _, _, _, T, rfl⟩
    exact winProbability_le_one game T
  exact le_antisymm (csSup_le ⟨1, hOne⟩ hUpper) (le_csSup ⟨1, hUpper⟩ hOne)

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearCommutingValue
