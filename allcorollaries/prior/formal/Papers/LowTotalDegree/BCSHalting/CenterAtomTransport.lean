module

public import Papers.LowTotalDegree.BCSHalting.CenterSignRounding
public import Papers.LowTotalDegree.BCSHalting.ALTHermitianCoarea
public import Papers.LowTotalDegree.BCSHalting.CenterSpectralContraction
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! Coordinate changes and unitary changes of basis transport real
center atoms, their form, and conjugation without changing coefficients. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterAtomTransport
open Matrix Finset CenterSignRounding CenterSpectralContraction ALTHermitianCoarea
open scoped BigOperators

variable {J I K : Type} [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "IX" => Matrix I I ℂ
local notation "KX" => Matrix K K ℂ

def starReindex (e : I ≃ K) : IX ≃⋆ₐ[ℂ] KX where
  __ := Matrix.reindexAlgEquiv ℂ ℂ e
  map_smul' c A := by
    ext i j
    rfl
  map_star' A := by
    ext i j
    rfl

def coordBasis (e : I ≃ K) (u : unitary KX) : IX ≃⋆ₐ[ℂ] KX :=
  (starReindex e).trans (basis u)

def mapUnitary (T : IX ≃⋆ₐ[ℂ] KX) (u : unitary IX) : unitary KX :=
  ⟨T u.val, Unitary.mem_iff.mpr <| by
    change star (T u.val) * T u.val = 1 ∧ T u.val * star (T u.val) = 1
    have h₁ : star u.val * u.val = (1 : IX) := Unitary.coe_star_mul_self u
    have h₂ : u.val * star u.val = (1 : IX) := Unitary.coe_mul_star_self u
    rw [← map_star, ← map_mul, ← map_mul, h₁, h₂, map_one]
    exact ⟨rfl, rfl⟩⟩

theorem conjugate_map (T : IX ≃⋆ₐ[ℂ] KX) (u : unitary IX) (X : IX) :
    conjugate (mapUnitary T u) (T X) = T (conjugate u X) := by
  change T u.val * T X * star (T u.val) = T (u.val * X * star u.val)
  rw [← map_star, ← map_mul, ← map_mul]

def mapAtoms (T : IX ≃⋆ₐ[ℂ] KX) (A : Atoms J I) : Atoms J K where
  p j := T (A.p j)
  hermitian j := by
    change star (T (A.p j)) = T (A.p j)
    rw [← map_star, show star (A.p j) = A.p j from (A.hermitian j).eq]
  mul i j := by
    rw [← map_mul, A.mul]
    by_cases h : i = j <;> simp [h]
  sum := by rw [← map_sum, A.sum, map_one]

theorem form_map (T : IX ≃⋆ₐ[ℂ] KX) (A : Atoms J I) (f : J → ℝ) :
    form (mapAtoms T A) f = T (form A f) := by
  simp only [form, mapAtoms, map_sum, map_smul]

omit [DecidableEq I] [DecidableEq K] in
theorem map_avg (T : IX ≃⋆ₐ[ℂ] KX) {S : Type} [Fintype S] (M : S → IX) :
    ((Fintype.card S : ℝ)⁻¹) • ∑ s, T (M s) =
      T (((Fintype.card S : ℝ)⁻¹) • ∑ s, M s) := by
  let c : ℂ := ((Fintype.card S : ℝ)⁻¹ : ℝ)
  have hL (Y : KX) : ((Fintype.card S : ℝ)⁻¹) • Y = c • Y :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hR (Y : IX) : ((Fintype.card S : ℝ)⁻¹) • Y = c • Y :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [hL, hR, map_smul, map_sum]

end Papers.LowTotalDegree.BCSHalting.CenterAtomTransport
