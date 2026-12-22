module

public import Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Tactic

/-! The literal three-output acceptance probabilities of arbitrary binary
POVMs equal the affine signed-correlation score. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactBorn

open Matrix QuantumParallelRepetition Cslib.BitString
open Finset hiding expect
open BCSHalting.ComparisonOperatorCauchy
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

variable {d₁ d₂ d₃ : Type} [Fintype d₁] [Fintype d₂] [Fintype d₃]
  [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]

abbrev D (d₁ d₂ d₃ : Type) := (d₁ × d₂) × d₃

variable (ρ : DensityMatrix (D d₁ d₂ d₃))
variable (A : Cslib.Quantum.POVM Bool d₁) (B : Cslib.Quantum.POVM Bool d₂)
  (C : Cslib.Quantum.POVM Bool d₃)

def effect (a b c : Bool) : Matrix (D d₁ d₂ d₃) (D d₁ d₂ d₃) ℂ :=
  (A.effect a ⊗ₖ B.effect b) ⊗ₖ C.effect c

def mass (a b c : Bool) : ℝ :=
  expect ρ (effect A B C a b c)

theorem mass_nonneg (a b c : Bool) : 0 ≤ mass ρ A B C a b c :=
  trace_mul_posSemidef_nonneg ρ.positive
    (((A.posSemidef a).kronecker (B.posSemidef b)).kronecker (C.posSemidef c))

private theorem expect_add {d : Type} [Fintype d] (σ : DensityMatrix d) (U V : Matrix d d ℂ) :
    expect σ (U + V) = expect σ U + expect σ V := by
  simp only [expect, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private theorem expect_sub {d : Type} [Fintype d] (σ : DensityMatrix d) (U V : Matrix d d ℂ) :
    expect σ (U - V) = expect σ U - expect σ V := by
  simp only [expect, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

theorem mass_one : (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, mass ρ A B C a b c) = 1 := by
  have hA : A.effect false + A.effect true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using A.sum_effect
  have hB : B.effect false + B.effect true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using B.sum_effect
  have hC : C.effect false + C.effect true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using C.sum_effect
  have he : (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, effect A B C a b c) = 1 := by
    calc
      _ = ((A.effect false + A.effect true) ⊗ₖ (B.effect false + B.effect true)) ⊗ₖ
          (C.effect false + C.effect true) := by
        simp only [Fintype.sum_bool, effect, Matrix.add_kronecker, Matrix.kronecker_add]
        abel
      _ = _ := by rw [hA, hB, hC, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  simp only [Fintype.sum_bool] at he ⊢
  simp only [mass, ← expect_add, he]
  simp only [expect, Matrix.mul_one, ρ.trace_one, Complex.one_re]

private theorem sub_left {J K : Type} (U V : Matrix J J ℂ) (W : Matrix K K ℂ) :
    (U - V) ⊗ₖ W = U ⊗ₖ W - V ⊗ₖ W := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

private theorem sub_right {J K : Type} (U : Matrix J J ℂ) (V W : Matrix K K ℂ) :
    U ⊗ₖ (V - W) = U ⊗ₖ V - U ⊗ₖ W := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]

def correlation : ℝ :=
  expect ρ ((A.observable ⊗ₖ B.observable) ⊗ₖ C.observable)

theorem correlation_is_sign_product :
    correlation ρ A B C = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      signVal a * signVal b * signVal c * mass ρ A B C a b c := by
  simp only [correlation, Cslib.Quantum.POVM.observable, sub_left,
    sub_right, expect_sub, Fintype.sum_bool, signVal_true, signVal_false, mass, effect]
  ring

def acceptProb (s : Bool) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    if Bool.xor (Bool.xor a b) c = s then mass ρ A B C a b c else 0

theorem accept_nonneg (s : Bool) : 0 ≤ acceptProb ρ A B C s := by
  unfold acceptProb
  exact sum_nonneg (fun a _ => sum_nonneg (fun b _ => sum_nonneg
    (fun c _ => ite_nonneg (mass_nonneg ρ A B C a b c) le_rfl)))

theorem accept_le_one (s : Bool) : acceptProb ρ A B C s ≤ 1 := by
  rw [← mass_one ρ A B C]
  unfold acceptProb
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro c _
  split
  · rfl
  · exact mass_nonneg ρ A B C a b c

theorem accept_eq_bias (s : Bool) :
    acceptProb ρ A B C s = (1 + signVal s * correlation ρ A B C) / 2 := by
  have h := mass_one ρ A B C
  rw [correlation_is_sign_product]
  cases s <;> simp [acceptProb, Bool.xor] at h ⊢ <;> linarith

end Papers.LowTotalDegree.ProjectionPCPCompactBorn
