module

public import Papers.LowTotalDegree.BCSHalting.ALTActualSymmetricPower
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

/-! Exact Hilbert--Schmidt coordinates for finite rectangular spectral theory. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTMatrixHilbert

open Matrix
open scoped InnerProductSpace ComplexOrder Matrix.Norms.Frobenius

variable {d : Type} [Fintype d]
local notation "M" => Matrix d d ℂ
abbrev H (d : Type) := PiLp 2 (fun _ : d => EuclideanSpace ℂ d)

omit [Fintype d] in
def coord : M ≃ₗ[ℂ] H d where
  toFun X := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => X i j))
  invFun x := Matrix.of fun i j => x i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inner_coord (X Y : M) : ⟪coord X, coord Y⟫_ℂ = (Xᴴ * Y).trace := by
  simp only [PiLp.inner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [RCLike.inner_apply', RCLike.star_def]
  rfl

theorem norm_coord (X : M) : ‖coord X‖ = ‖X‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖coord X‖ ^ 2 = (⟪coord X, coord X⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := by rw [inner_coord, ALTProjectionThreshold.frobenius_sq_trace]

def supported (P Q : M) : Submodule ℂ M where
  carrier := {X | P * X = X ∧ X * Q = X}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨hA₁, hA₂⟩ ⟨hB₁, hB₂⟩
    exact ⟨by rw [Matrix.mul_add, hA₁, hB₁], by rw [Matrix.add_mul, hA₂, hB₂]⟩
  smul_mem' := by
    rintro a X ⟨hX₁, hX₂⟩
    exact ⟨by rw [Matrix.mul_smul, hX₁], by rw [Matrix.smul_mul, hX₂]⟩

def rectangle (P Q : M) : Submodule ℂ (H d) := (supported P Q).comap coord.symm.toLinearMap

@[simp]
theorem mem_rectangle (P Q : M) (X : H d) :
    X ∈ rectangle P Q ↔ P * coord.symm X = coord.symm X ∧
      coord.symm X * Q = coord.symm X := Iff.rfl

def rectangleMap (P Q : M) (F : M →ₗ[ℂ] M)
    (hF : ∀ X ∈ supported P Q, F X ∈ supported P Q) : rectangle P Q →ₗ[ℂ] rectangle P Q where
  toFun X := ⟨coord (F (coord.symm X.val)), by
    have hx : coord.symm X.val ∈ supported P Q := X.property
    change coord.symm (coord (F (coord.symm X.val))) ∈ supported P Q
    rw [LinearEquiv.symm_apply_apply]
    exact hF _ hx⟩
  map_add' X Y := by ext; simp
  map_smul' a X := by ext; simp

theorem rectangleMap_symmetric (P Q : M) (F : M →ₗ[ℂ] M)
    (hF : ∀ X ∈ supported P Q, F X ∈ supported P Q)
    (hSym : ∀ X Y : M, ((F X)ᴴ * Y).trace = (Xᴴ * F Y).trace) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥(rectangle P Q)) (rectangleMap P Q F hF) := by
  intro X Y
  change ⟪coord (F (coord.symm X.val)), Y.val⟫_ℂ =
    ⟪X.val, coord (F (coord.symm Y.val))⟫_ℂ
  calc
    _ = ⟪coord (F (coord.symm X.val)), coord (coord.symm Y.val)⟫_ℂ := by
      rw [LinearEquiv.apply_symm_apply]
    _ = ⟪coord (coord.symm X.val), coord (F (coord.symm Y.val))⟫_ℂ := by
      simp only [inner_coord]
      exact hSym _ _
    _ = _ := by rw [LinearEquiv.apply_symm_apply]

theorem exists_real_eigenbasis (P Q : M) (F : M →ₗ[ℂ] M)
    (hF : ∀ X ∈ supported P Q, F X ∈ supported P Q)
    (hSym : ∀ X Y : M, ((F X)ᴴ * Y).trace = (Xᴴ * F Y).trace) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ (rectangle P Q))) ℂ (rectangle P Q),
      ∃ lam : Fin (Module.finrank ℂ (rectangle P Q)) → ℝ,
        ∀ i, F (coord.symm (b i).val) = (lam i : ℂ) • coord.symm (b i).val := by
  let A := rectangleMap P Q F hF
  have hA := rectangleMap_symmetric P Q F hF hSym
  let b := hA.eigenvectorBasis rfl
  let lam := hA.eigenvalues rfl
  refine ⟨b, lam, fun i => ?_⟩
  have hh : A (b i) = (lam i : ℂ) • b i := hA.apply_eigenvectorBasis rfl i
  have h := congrArg (fun y : rectangle P Q => coord.symm y.val) hh
  simpa only [A, rectangleMap, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.symm_apply_apply, Submodule.coe_smul, map_smul] using h

theorem matrix_eigenvector_norm (P Q : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ (rectangle P Q))) ℂ (rectangle P Q))
    (i : Fin (Module.finrank ℂ (rectangle P Q))) :
    ‖coord.symm (b i).val‖ = 1 := by
  rw [← norm_coord, LinearEquiv.apply_symm_apply]
  exact b.norm_eq_one i

end Papers.LowTotalDegree.BCSHalting.ALTMatrixHilbert
