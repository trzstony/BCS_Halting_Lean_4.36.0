module

public import Papers.LowTotalDegree.BCSHalting.MatrixRationalSOSCandidate
public import Papers.LowTotalDegree.BCSHalting.GroupAlgebraOperatorForm
import Mathlib.Tactic

/-! The candidate and exhibited Gram sum can both be evaluated in the free
group on the letters, with no use of the matrix-group relations. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.RationalSOSFreeGroupEvaluation

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GroupAlgebraSOSSeparation
open GaussianRationalGroupAlgebra GaussianRationalSOSResidual RationalSOSWordChecker
open MatrixRationalSOSCandidate GroupAlgebraOperatorForm
open HaltingGroupWitness (Word value value_cons value_nil value_append wordInverse
  value_wordInverse)
open scoped ComplexGroupAlgebraStar BigOperators

variable {I : Type}

def asFree (w : Word I) : FreeGroup I := value FreeGroup.of w

@[simp] theorem asFree_nil : asFree ([] : Word I) = 1 := rfl

@[simp] theorem asFree_append (x y : Word I) : asFree (x ++ y) = asFree x * asFree y :=
  value_append _ _ _

@[simp] theorem asFree_inverse (w : Word I) : asFree (wordInverse w) = (asFree w)⁻¹ :=
  value_wordInverse _ _

theorem lift_asFree {G : Type} [Group G] (U : I → G) (w : Word I) :
    FreeGroup.lift U (asFree w) = value U w := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rcases s with ⟨i, b⟩
    change FreeGroup.lift U ((if b then (FreeGroup.of i)⁻¹ else FreeGroup.of i) * asFree w) =
      (if b then (U i)⁻¹ else U i) * value U w
    cases b <;> simp [ih]

theorem interpret_monomial_free (w : Word I) :
    interpret asFree (monomial w) = ofGroup (asFree w) := by
  simp [monomial, ofGroup, MonoidAlgebra.of_apply]

theorem interpret_rawDefect_free (w : Word I) :
    interpret asFree (rawDefect w) = (defect (asFree w)).val := by
  rw [rawDefect, interpret_mul _ List.append asFree_append, interpret_star _ _ asFree_inverse,
    interpret_append, interpret_neg, interpret_monomial_free, interpret_monomial_free,
    asFree_nil, map_one, ← sub_eq_add_neg]
  rfl

private theorem interpret_energy_free (S : List (Word I)) :
    interpret asFree (S.flatMap rawDefect) = (S.map fun w => (defect (asFree w)).val).sum := by
  induction S with
  | nil => rfl
  | cons w S ih => simp [interpret_rawDefect_free, ih]

theorem interpret_candidate_free (S : List (Word I)) (w : Word I)
    (C β : PrimitiveGaussianCodes.RatCode) :
    interpret asFree (rawCandidate S w C β) =
      (candidate (fun j : Fin S.length => asFree (S.get j)) (asFree w)
        (PrimitiveGaussianCodes.ratValue C : ℝ) (PrimitiveGaussianCodes.ratValue β : ℝ)).val := by
  have half : PrimitiveGaussianCodes.ratValue (1, 0, 1) = 1 / 2 := by
    norm_num [PrimitiveGaussianCodes.ratValue, PrimitiveGaussianCodes.denominator]
  rw [rawCandidate, interpret_append, interpret_append, interpret_scale, interpret_energy_free,
    interpret_neg, interpret_rawDefect_free, interpret_scale, PrimitiveGaussianCodes.ratValue_mul,
    half, interpret_monomial_free, asFree_nil, map_one]
  simp only [candidate, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    Submodule.coe_sum, identity, ← sub_eq_add_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  simp only [mul_one_div, List.get_eq_getElem]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem expand_nonnegative (π : FreeGroup I →* (H ≃ₗᵢ[ℂ] H)) (x : H)
    (c : Certificate (Word I)) (h : ∀ q ∈ c, 0 ≤ PrimitiveGaussianCodes.ratValue q.1) :
    0 ≤ expect π x (interpret asFree (expand List.append wordInverse c)) := by
  rw [interpret_expand _ List.append _ asFree_append asFree_inverse]
  have hh (q : ℚ × Alg (FreeGroup I)) (hq : q ∈ interpretCert asFree c) :
      0 ≤ expect π x (term q) := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    rw [expect_term]
    exact mul_nonneg (by exact_mod_cast h a ha) (sq_nonneg _)
  rw [map_list_sum, List.map_map]
  apply List.sum_nonneg
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact hh a ha

end Papers.LowTotalDegree.BCSHalting.RationalSOSFreeGroupEvaluation
