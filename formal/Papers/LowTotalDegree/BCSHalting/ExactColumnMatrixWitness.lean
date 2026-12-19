module

public import Papers.LowTotalDegree.BCSHalting.ExactColumnModule
public import Papers.LowTotalDegree.BCSHalting.MatrixGroupWords
import Mathlib.Tactic

/-! Entrywise finite specialization realizes the covariance assumptions
from the previous exact extraction lemma. Thus halting is equivalent to
the existence of an exact finite covariance system, with precisely the
four specified killed coefficients and the marked column surviving. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ExactColumnMatrixWitness

open ExactColumnModule FiniteMatrixSpecialization MatrixGroupWords
open Turing FourRelatorCompiler TableauPeriodicAlgebra

variable {ι A R : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Ring R]

theorem transvection_same_col {i j k : ι} (h : i ≠ k) (h' : j ≠ k) (a b : R) :
    Commute (transvectionUnit i k h a) (transvectionUnit j k h' b) := by
  apply Units.ext
  change (1 + Matrix.single i k a) * (1 + Matrix.single j k b) =
    (1 + Matrix.single j k b) * (1 + Matrix.single i k a)
  have h₁ : Matrix.single i k a * Matrix.single j k b = 0 :=
    Matrix.single_mul_single_of_ne a i k j h'.symm b
  have h₂ : Matrix.single j k b * Matrix.single i k a = 0 :=
    Matrix.single_mul_single_of_ne b j k i h.symm a
  simp only [Matrix.mul_add, Matrix.add_mul, one_mul, mul_one, h₁, h₂, add_zero]
  abel

theorem transvection_covariance {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : R) :
    transvectionUnit i j hij a * transvectionUnit j k hjk b * (transvectionUnit i j hij a)⁻¹ =
      transvectionUnit j k hjk b * transvectionUnit i k hik (a * b) := by
  have h := congrArg (fun x => x * transvectionUnit j k hjk b)
    (transvection_comm hij hjk hik a b)
  rw [← (transvection_same_col hik hjk (a * b) b).eq]
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

def addTransvection {i j : ι} (hij : i ≠ j) (φ : A →+* R) :
    A →+ Additive ((Matrix ι ι R)ˣ) where
  toFun a := Additive.ofMul (transvectionUnit i j hij (φ a))
  map_zero' := by
    change Additive.ofMul (transvectionUnit i j hij (φ 0)) = Additive.ofMul 1
    rw [map_zero, transvectionUnit_zero]
  map_add' a b := by
    change Additive.ofMul (transvectionUnit i j hij (φ (a + b))) =
      Additive.ofMul (transvectionUnit i j hij (φ a) * transvectionUnit i j hij (φ b))
    rw [map_add, transvectionUnit_mul]

def matrixColumns (φ : A →+* R) : Columns A ((Matrix (Fin 3) (Fin 3) R)ˣ) where
  z₁ := addTransvection (show (0 : Fin 3) ≠ 2 by decide) φ
  z₂ := addTransvection (show (1 : Fin 3) ≠ 2 by decide) φ
  t₁₂ a := transvectionUnit (0 : Fin 3) 1 (by decide) (φ a)
  t₂₁ a := transvectionUnit (1 : Fin 3) 0 (by decide) (φ a)
  cov₁₂ := by
    intro s a
    change transvectionUnit (0 : Fin 3) 1 (by decide) (φ s) *
      transvectionUnit 1 2 (by decide) (φ a) *
      (transvectionUnit 0 1 (by decide) (φ s))⁻¹ = transvectionUnit 1 2 (by decide) (φ a) *
      transvectionUnit 0 2 (by decide) (φ (s * a))
    rw [map_mul]
    exact transvection_covariance (by decide) (by decide) (by decide) (φ s) (φ a)
  cov₂₁ := by
    intro s a
    change transvectionUnit (1 : Fin 3) 0 (by decide) (φ s) *
      transvectionUnit 0 2 (by decide) (φ a) *
      (transvectionUnit 1 0 (by decide) (φ s))⁻¹ = transvectionUnit 0 2 (by decide) (φ a) *
      transvectionUnit 1 2 (by decide) (φ (s * a))
    rw [map_mul]
    exact transvection_covariance (by decide) (by decide) (by decide) (φ s) (φ a)

structure FiniteCovariance (f : Fin 4 → A) (w : A) where
  Q : Type
  [group : Group Q]
  [finite : Finite Q]
  cols : Columns A Q
  kills : ∀ i, cols.t₁₂ (f i) = 1
  detects : cols.z₁ w ≠ 0

attribute [instance] FiniteCovariance.group FiniteCovariance.finite

def finiteCovarianceOfAlgebra [Finite R] (φ : A →+* R) (f : Fin 4 → A) (w : A)
    (hf : ∀ i, φ (f i) = 0) (hw : φ w ≠ 0) : FiniteCovariance f w := by
  let Q := (Matrix (Fin 3) (Fin 3) R)ˣ
  letI : Finite Q := Finite.of_injective (fun u : Q => u.val) Units.val_injective
  refine {
    Q := Q
    group := inferInstance
    finite := inferInstance
    cols := matrixColumns φ
    kills := ?_
    detects := ?_ }
  · intro i
    change transvectionUnit (0 : Fin 3) 1 (by decide) (φ (f i)) = 1
    rw [hf i]
    exact transvectionUnit_zero (by decide)
  · intro hz
    apply transvection_ne_one (show (0 : Fin 3) ≠ 2 by decide) hw
    exact congrArg Additive.toMul hz

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- Exact finite two-column systems are equivalent to genuine halting. -/
theorem halts_iff_finite_covariance (M : TM0.Machine Γ Λ) (input : List Γ) :
    (TM0.eval M input).Dom ↔
      Nonempty (FiniteCovariance
        (fun i => (equationsOf M input i).polynomial) witness.polynomial) := by
  constructor
  · intro h
    obtain ⟨R, _, _, _, φ, hw, hf⟩ := (halts_iff_finite_four_relator_model M input).1 h
    exact ⟨finiteCovarianceOfAlgebra φ.toRingHom _ _ hf hw⟩
  · rintro ⟨C⟩
    exact halts_of_finite_columns C.cols M input C.kills C.detects

end Papers.LowTotalDegree.BCSHalting.ExactColumnMatrixWitness
