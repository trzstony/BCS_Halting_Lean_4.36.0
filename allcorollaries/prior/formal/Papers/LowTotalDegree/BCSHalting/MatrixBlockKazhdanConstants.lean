module

public import Papers.LowTotalDegree.BCSHalting.MatrixBlockDisplacement
import Mathlib.Tactic

/-! Substitution of the diagonal Kazhdan displacement bound gives exactly
the polynomial factors used in §6. The diagonal estimate itself still
requires the corresponding Kazhdan constant. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixBlockKazhdanConstants

open MatrixBlockDecomposition MatrixBlockFactorEntries MatrixBlockDisplacement
open FiniteMatrixSpecialization

noncomputable def elementaryConstant (κ : ℝ) : ℝ := 2 + 4 / κ

section H

variable {I J A E : Type} [Ring A] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Encodable I] [Encodable J] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Subgroup (HUnits I J Unit A)}

theorem h_constant (U : S →* (E ≃ₗᵢ[ℂ] E)) (ξ : E) (κ δ : ℝ)
    (hJ : 1 < Fintype.card J) (L : (Matrix J J A)ˣ)
    (v : Matrix J Unit A) (B : Matrix I J A) (c : Matrix I Unit A)
    (hMid : ∀ {j l : J} (hjl : j ≠ l) (a : A),
      Bound U ξ (midSingle I Unit hjl a) ((2 / κ) * δ))
    (hUnitB : ∀ i j, Bound U ξ (bSingle Unit i j (1 : A)) δ)
    (hUnitV : ∀ j k, Bound U ξ (vSingle I j k (1 : A)) δ)
    (hDiag : Bound U ξ (rightDiag I (leftDiag Unit L)) ((2 / κ) * δ)) :
    Bound U ξ (hBlock L v B c)
      ((2 / κ + Fintype.card J * (Fintype.card I + 1) * elementaryConstant κ +
        2 * Fintype.card I * (elementaryConstant κ + 1)) * δ) := by
  apply (hBlock_displacement U ξ δ ((2 / κ) * δ) hMid hUnitB hUnitV hJ L v B c hDiag).mono
  simp only [Fintype.card_unit, Nat.cast_one, mul_one]
  unfold elementaryConstant
  ring_nf
  exact le_rfl

end H

section Parabolic

variable {I J A E : Type} [Ring A] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Encodable I] [Encodable J] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Subgroup (Matrix (I ⊕ J) (I ⊕ J) A)ˣ}

theorem parabolic_constant (U : S →* (E ≃ₗᵢ[ℂ] E)) (ξ : E) (κ δ : ℝ)
    (hJ : 1 < Fintype.card J) (L : (Matrix J J A)ˣ) (B : Matrix I J A)
    (hDiag : Bound U ξ (rightDiag I L) ((2 / κ) * δ))
    (hElementary : ∀ {j l : J} (hjl : j ≠ l) (a : A),
      Bound U ξ (rightDiag I (transvectionUnit j l hjl a)) ((2 / κ) * δ))
    (hUnit : ∀ i j, Bound U ξ (upperRight (Matrix.single i j (1 : A))) δ) :
    Bound U ξ (parabolic L B)
      ((2 / κ + Fintype.card I * Fintype.card J * elementaryConstant κ) * δ) := by
  apply (parabolic_displacement U ξ hJ δ ((2 / κ) * δ) L B hDiag hElementary hUnit).mono
  unfold elementaryConstant
  ring_nf
  exact le_rfl

end Parabolic

end Papers.LowTotalDegree.BCSHalting.MatrixBlockKazhdanConstants
