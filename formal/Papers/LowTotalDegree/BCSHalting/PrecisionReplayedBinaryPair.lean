module

public import Papers.LowTotalDegree.BCSHalting.PrecisionReplayedComponent
import Mathlib.Tactic

/-! Derive the two binary transports from the exact tested elementary
covariance on the two chosen coordinates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionReplayedBinaryPair

open Filter Matrix CorrectedCodeMatrixAction FiniteMatrixSpecialization
open CenterSignRounding BinaryAdaptedCoordinates BinarySpanTransport BinaryLinearElementary
open BinaryFrameTransitivity TracialBLRModule TracialBinaryOrbit TracialInvariantSignCorrection
open TracialCenterInvariantL2
open TracialUnitaryQuotient (GroupQuotient)

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R] [CharP R 2]
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : Columns (I := I))
local notation "t[" i "," j "," h "]" => transvectionUnit i j h (1 : ZMod 2)

omit [Fintype I] in
theorem independent_basis_pair {i j : I} (hij : i ≠ j) :
    LinearIndependent (ZMod 2) ![e[i], e[j]] := by
  refine independent_pair_of_distinct (basis_ne_zero i) (basis_ne_zero j) ?_
  intro h
  have hz : (1 : ZMod 2) = 0 := by
    simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hij] using congrFun h i
  exact one_ne_zero hz

theorem transvection_first_basis {i j : I} (hij : i ≠ j) :
    linearOfUnit t[i,j,hij] e[i] = e[i] := by
  rw [linearOfUnit_apply]
  change ((1 : Matrix I I (ZMod 2)) + Matrix.single i j 1) *ᵥ e[i] = e[i]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq,
    Pi.single_eq_of_ne hij.symm, mul_zero, zero_smul, add_zero]

def toOther {i j : I} (hij : i ≠ j) :
    (Matrix I I (ZMod 2))ˣ := t[i,j,hij] * t[j,i,hij.symm]

def toSum {i j : I} (hij : i ≠ j) :
    (Matrix I I (ZMod 2))ˣ := t[j,i,hij.symm]

theorem toOther_basis {i j : I} (hij : i ≠ j) :
    linearOfUnit (toOther hij) e[i] = e[j] := by
  rw [toOther, linearOfUnit_mul, unit_transvection_basis j i hij.symm, map_add,
    transvection_first_basis hij, unit_transvection_basis i j hij]
  calc
    e[i] + (e[j] + e[i]) = e[j] + (e[i] + e[i]) := by abel
    _ = e[j] := by rw [BinaryBLRRows.add_self, add_zero]

theorem toSum_basis {i j : I} (hij : i ≠ j) :
    linearOfUnit (toSum hij) e[i] = e[i] + e[j] :=
  unit_transvection_basis j i hij.symm

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (φ : elementary I R →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)
local notation "S" => Signs dim Ω Z
local notation "c[" g "]" => conjugateSign dim Ω Z φ hPres g

theorem toSum_covariance {i j : I} (hij : i ≠ j) (z₁ z₂ : S)
    (h : c[root j i hij.symm 1] z₁ = z₁ * z₂) :
    c[binaryGL (toSum hij)] z₁ = z₁ * z₂ := by
  simpa only [toSum, binaryGL_transvection, map_one] using h

theorem toOther_covariance {i j : I} (hij : i ≠ j) (z₁ z₂ : S)
    (hij₁ : c[root i j hij 1] z₁ = z₁)
    (hij₂ : c[root i j hij 1] z₂ = z₂ * z₁)
    (hji₁ : c[root j i hij.symm 1] z₁ = z₁ * z₂) :
    c[binaryGL (toOther hij)] z₁ = z₂ := by
  rw [toOther, map_mul, binaryGL_transvection, binaryGL_transvection, map_one,
    conj_mul_group, hji₁, conj_mul_sign, hij₁, hij₂]
  have hSq : z₁ * z₁ = 1 := Subtype.ext (TracialCenterSignModule.sign_square dim
    (Ω : Filter ℕ) Z z₁.property)
  calc
    z₁ * (z₂ * z₁) = (z₁ * z₁) * z₂ := by ac_rfl
    _ = z₂ := by rw [hSq, one_mul]

end Papers.LowTotalDegree.BCSHalting.PrecisionReplayedBinaryPair
