module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearRegular
public import Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore
import Mathlib.Tactic

/-! Exact projective measurements and Born probabilities on the actual
regular Hilbert space, with the usual commuting-operator semantics. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearMeasurements

open NonhyperlinearRegular QuantumParallelRepetition
open scoped InnerProductSpace BigOperators

variable {G : Type}

structure Projection (P : Op G) : Prop where
  selfAdjoint : star P = P
  idempotent : P * P = P

theorem projection_product {P Q : Op G} (hP : Projection P) (hQ : Projection Q)
    (hc : Commute P Q) : Projection (P * Q) := by
  constructor
  · rw [star_mul, hP.selfAdjoint, hQ.selfAdjoint, hc.eq]
  · rw [hc.symm.mul_mul_mul_comm, hP.idempotent, hQ.idempotent]

structure PVM (A : Type) [Fintype A] (G : Type) where
  effect : A → Op G
  projection : ∀ a, Projection (effect a)
  complete : ∑ a, effect a = 1

def bitSign (b : Bool) : ℂ := if b then -1 else 1

def split (X : Op G) (b : Bool) : Op G :=
  (1 / 2 : ℂ) • (if b then 1 - X else 1 + X)

theorem smul_op_mul (c : ℂ) (A B : Op G) : (c • A) * B = c • (A * B) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem op_mul_smul (c : ℂ) (A B : Op G) : A * (c • B) = c • (A * B) := by
  apply ContinuousLinearMap.ext
  intro x
  exact A.map_smul c (B x)

theorem split_commute_left {X Y : Op G} (h : Commute X Y) (a : Bool) :
    Commute (split X a) Y := by
  change split X a * Y = Y * split X a
  unfold split
  rw [smul_op_mul, op_mul_smul]
  congr 1
  cases a
  · change (1 + X) * Y = Y * (1 + X)
    rw [add_mul, mul_add, one_mul, mul_one, h.eq]
  · change (1 - X) * Y = Y * (1 - X)
    rw [sub_mul, mul_sub, one_mul, mul_one, h.eq]

theorem split_commute {X Y : Op G} (h : Commute X Y) (a b : Bool) :
    Commute (split X a) (split Y b) :=
  (split_commute_left (split_commute_left h a).symm b).symm

theorem split_projection (X : Op G) (hX : star X = X) (hSq : X * X = 1)
    (b : Bool) : Projection (split X b) := by
  constructor
  · have hh : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    unfold split
    rw [star_smul, hh]
    congr 1
    cases b
    · change star (1 + X) = 1 + X
      rw [star_add (1 : Op G) X, star_one, hX]
    · change star (1 - X) = 1 - X
      rw [star_sub (1 : Op G) X, star_one, hX]
  · let Z : Op G := if b then 1 - X else 1 + X
    have hsum : Z * Z = Z + Z := by
      cases b
      · change (1 + X) * (1 + X) = (1 + X) + (1 + X)
        rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hSq]
        abel
      · change (1 - X) * (1 - X) = (1 - X) + (1 - X)
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hSq]
        abel
    change ((1 / 2 : ℂ) • Z) * ((1 / 2 : ℂ) • Z) = (1 / 2 : ℂ) • Z
    rw [smul_op_mul, op_mul_smul, smul_smul, hsum, ← two_smul ℂ, smul_smul]
    norm_num

theorem split_complete (X : Op G) : ∑ b : Bool, split X b = 1 := by
  rw [Fintype.sum_bool]
  change (1 / 2 : ℂ) • (1 - X) + (1 / 2 : ℂ) • (1 + X) = 1
  rw [← smul_add (1 / 2 : ℂ) ((1 : Op G) - X) (1 + X)]
  have h₂ : 1 - X + (1 + X) = (2 : ℂ) • (1 : Op G) := by
    calc
      _ = 1 + 1 := by abel
      _ = _ := (two_smul ℂ (1 : Op G)).symm
  rw [h₂, smul_smul]
  norm_num

def binary (X : Op G) (hX : star X = X) (hSq : X * X = 1) : PVM Bool G :=
  ⟨split X, split_projection X hX hSq, split_complete X⟩

theorem split_eigen (X : Op G) (hSq : X * X = 1) (b : Bool) :
    X * split X b = bitSign b • split X b := by
  cases b
  · change X * ((1 / 2 : ℂ) • (1 + X)) = (1 : ℂ) • ((1 / 2 : ℂ) • (1 + X))
    rw [one_smul, op_mul_smul, mul_add, mul_one, hSq, add_comm X]
  · change X * ((1 / 2 : ℂ) • (1 - X)) = (-1 : ℂ) • ((1 / 2 : ℂ) • (1 - X))
    rw [neg_one_smul ℂ ((1 / 2 : ℂ) • ((1 : Op G) - X)), op_mul_smul, mul_sub, mul_one, hSq,
      ← smul_neg (1 / 2 : ℂ) ((1 : Op G) - X), neg_sub]

theorem split_exclusive (X : Op G) (hSq : X * X = 1) (a b : Bool) (h : a ≠ b) :
    split X a * split X b = 0 := by
  cases a <;> cases b
  · exact (h rfl).elim
  · change ((1 / 2 : ℂ) • (1 + X)) * ((1 / 2 : ℂ) • (1 - X)) = 0
    rw [smul_op_mul, op_mul_smul, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hSq,
      add_comm, show X - 1 + (1 - X) = 0 by abel]
    have hz : (1 / 2 : ℂ) • (0 : Op G) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      change (1 / 2 : ℂ) • (0 : Hilbert G) = 0
      exact smul_zero _
    rw [hz, hz]
  · change ((1 / 2 : ℂ) • (1 - X)) * ((1 / 2 : ℂ) • (1 + X)) = 0
    rw [smul_op_mul, op_mul_smul, sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hSq,
      add_comm X, sub_self]
    simp
  · exact (h rfl).elim

theorem projection_vector_inner (P : Op G) (hP : Projection P) (x : Hilbert G) :
    ‖P x‖ ^ 2 = (inner ℂ x (P x)).re := by
  calc
    ‖P x‖ ^ 2 = (inner ℂ (P x) (P x)).re := (inner_self_eq_norm_sq (𝕜 := ℂ) (P x)).symm
    _ = (inner ℂ x (((star P) * P) x)).re :=
      congrArg Complex.re (ContinuousLinearMap.adjoint_inner_right P x (P x)).symm
    _ = _ := by rw [hP.selfAdjoint, hP.idempotent]

theorem pvm_mass {A : Type} [Fintype A] (P : PVM A G) (x : Hilbert G) :
    ∑ a, ‖P.effect a x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [projection_vector_inner _ (P.projection _) x]
  rw [← Complex.re_sum, ← inner_sum, ← sum_apply, P.complete, one_apply_eq_self]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

structure Strategy (X Y A B G : Type) [Fintype A] [Fintype B] where
  vector : Hilbert G
  unit_vector : ‖vector‖ = 1
  alice : X → PVM A G
  bob : Y → PVM B G
  commutation : ∀ x y a b, Commute ((alice x).effect a) ((bob y).effect b)

variable {X Y A B : Type} [Fintype A] [Fintype B]

def probability (S : Strategy X Y A B G) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  ‖(S.alice x).effect a ((S.bob y).effect b S.vector)‖ ^ 2

theorem probability_eq_born (S : Strategy X Y A B G) (x : X) (y : Y) (a : A) (b : B) :
    probability S x y a b =
      (inner ℂ S.vector (((S.alice x).effect a * (S.bob y).effect b) S.vector)).re :=
  projection_vector_inner _ (projection_product ((S.alice x).projection a)
    ((S.bob y).projection b) (S.commutation x y a b)) S.vector

theorem probability_mass (S : Strategy X Y A B G) (x : X) (y : Y) :
    (∑ a, ∑ b, probability S x y a b) = 1 := by
  rw [Finset.sum_comm]
  simp_rw [probability, pvm_mass]
  rw [S.unit_vector, one_pow]

variable [Fintype X] [Fintype Y]

def winProbability (game : Game X Y A B) (S : Strategy X Y A B G) : ℝ :=
  ∑ x, ∑ y, game.questionWeight x y *
    ∑ a, ∑ b, if game.predicate x y a b then probability S x y a b else 0

theorem winsPerfect (game : Game X Y A B) (S : Strategy X Y A B G)
    (h : ∀ x y a b, 0 < game.questionWeight x y → game.predicate x y a b = false →
      (S.alice x).effect a ((S.bob y).effect b S.vector) = 0) :
    winProbability game S = 1 := by
  unfold winProbability
  rw [← game.weight_normalized]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : 0 < game.questionWeight x y
  · have he (a : A) (b : B) :
        (if game.predicate x y a b then probability S x y a b else 0) =
          probability S x y a b := by
      cases hp : game.predicate x y a b
      · simp [probability, h x y a b hxy hp]
      · simp
    simp_rw [he]
    rw [probability_mass, mul_one]
  · rw [le_antisymm (not_lt.mp hxy) (game.weight_nonneg x y), zero_mul]

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearMeasurements
