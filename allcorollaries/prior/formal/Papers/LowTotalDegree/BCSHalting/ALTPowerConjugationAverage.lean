module

public import Papers.LowTotalDegree.BCSHalting.ALTActualSchwarz
import Mathlib.Tactic

/-! Every actual block-reducing smoothing power is a finite uniform
average of unitary conjugations. The word-index family automatically
grows with the depth but its size never enters the energy estimates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPowerConjugationAverage

open Matrix ALTMatrixSmoothing ALTLazyMatrixDecay ALTActualSchwarz
open scoped ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

def conjugationAverage {S : Type} [Fintype S] (U : S → unitary M) : M →ₗ[ℂ] M :=
  (Fintype.card S : ℝ)⁻¹ • ∑ j, conjMap (U j)

theorem conjugationAverage_apply {S : Type} [Fintype S] (U : S → unitary M) (X : M) :
    conjugationAverage U X = (Fintype.card S : ℝ)⁻¹ • ∑ j, conjMap (U j) X := by
  simp only [conjugationAverage, LinearMap.smul_apply, LinearMap.sum_apply]

theorem conjMap_comp (u v : unitary M) (X : M) :
    conjMap u (conjMap v X) = conjMap (u * v) X := by
  change (u : M) * ((v : M) * X * (v : M)ᴴ) * (u : M)ᴴ =
    ((u : M) * (v : M)) * X * ((u : M) * (v : M))ᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conjMap_unit (X : M) : conjMap (1 : unitary M) X = X := by
  change (1 : M) * X * (1 : M)ᴴ = X
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem conjugationAverage_mul {S T : Type} [Fintype S] [Fintype T]
    (U : S → unitary M) (V : T → unitary M) :
    conjugationAverage U * conjugationAverage V =
      conjugationAverage (fun j : S × T => U j.1 * V j.2) := by
  apply LinearMap.ext
  intro X
  rw [mul_apply_eq_comp]
  simp only [conjugationAverage_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_sum]
  simp_rw [conjMap_comp, ← Finset.smul_sum, smul_smul]
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  congr 1
  simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, mul_comm]
  exact (Complex.ofReal_mul _ _).symm

def stepUnits {k : Type} (U : k → unitary M) (j : (k × Bool) × Bool) : unitary M :=
  if j.2 then pair U j.1 else 1

theorem step_average {k : Type} [Fintype k] [Nonempty k] (U : k → unitary M) :
    transition U = conjugationAverage (stepUnits U) := by
  apply LinearMap.ext
  intro X
  rw [transition_eq_avg, avg, conjugationAverage_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.2
  · simp only [stepUnits, sample, ite_eq_left h]
  · simp only [stepUnits, sample, ite_eq_right h, conjMap_unit]

structure AverageModel (F : M →ₗ[ℂ] M) where
  index : Type
  finite : Fintype index
  inhabited : Nonempty index
  unit : index → unitary M
  eq_map : F = @conjugationAverage d _ _ index finite unit

def transition_power_model {k : Type} [Fintype k] [Nonempty k] (U : k → unitary M) (N : ℕ) :
    AverageModel (transition U ^ N) := by
  induction N with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, fun _ => 1, ?_⟩
    apply LinearMap.ext
    intro X
    simp only [pow_zero, one_apply_eq_self, conjugationAverage_apply, Fintype.card_punit,
      Nat.cast_one, inv_one, one_smul, Finset.sum_const, Finset.card_univ, conjMap_unit]
  | succ N ih =>
    let _ : Fintype ih.index := ih.finite
    let _ : Nonempty ih.index := ih.inhabited
    refine ⟨((k × Bool) × Bool) × ih.index, inferInstance, inferInstance,
      fun s => stepUnits U s.1 * ih.unit s.2, ?_⟩
    calc
      _ = transition U * transition U ^ N := pow_succ' _ _
      _ = conjugationAverage (stepUnits U) * conjugationAverage ih.unit :=
        congrArg₂ (· * ·) (step_average U) ih.eq_map
      _ = _ := conjugationAverage_mul (stepUnits U) ih.unit

end Papers.LowTotalDegree.BCSHalting.ALTPowerConjugationAverage
