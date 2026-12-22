module

public import Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace
public import Papers.LowTotalDegree.BCSHalting.EffectiveMatrixSOS
public import Papers.LowTotalDegree.BCSHalting.WeightedCutSigns
import Mathlib.Tactic

/-! Normalized matrix energies as exact squared norms of linear maps
into finite-dimensional Hilbert spaces, for random-sign cancellation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTEnergyVectors

open Matrix ALTNormalizedCoarea ALTMatrixCoarea ALTProjectionTrace EffectiveMatrixSOS
open scoped Matrix.Norms.Frobenius

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]

def commMatrix (u : unitary (Matrix n n ℂ)) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := (u : Matrix n n ℂ) * X - X * (u : Matrix n n ℂ)
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' r X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

def rawEnergyVec (U : k → unitary (Matrix n n ℂ)) :
    Matrix n n ℂ →ₗ[ℂ] PiLp 2 (fun _ : k => HS n) where
  toFun X := WithLp.toLp 2 fun g => EffectiveMatrixSOS.vec (commMatrix (U g) X)
  map_add' X Y := by
    apply WithLp.ofLp_injective
    funext g
    change EffectiveMatrixSOS.vec (commMatrix (U g) (X + Y)) =
      EffectiveMatrixSOS.vec (commMatrix (U g) X) + EffectiveMatrixSOS.vec (commMatrix (U g) Y)
    rw [map_add, map_add]
  map_smul' r X := by
    apply WithLp.ofLp_injective
    funext g
    change EffectiveMatrixSOS.vec (commMatrix (U g) (r • X)) =
      r • EffectiveMatrixSOS.vec (commMatrix (U g) X)
    rw [map_smul, map_smul]

theorem rawEnergy_norm_sq (U : k → unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖rawEnergyVec U X‖ ^ 2 = energy U X := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ g, ‖EffectiveMatrixSOS.vec (commMatrix (U g) X)‖ ^ 2) = energy U X
  simp only [norm_vec, commMatrix, LinearMap.coe_mk, AddHom.coe_mk, energy]

def energyVec (U : k → unitary (Matrix n n ℂ)) :
    Matrix n n ℂ →ₗ[ℂ] PiLp 2 (fun _ : k => HS n) :=
  ((↑(√(denom n k))⁻¹ : ℂ)) • rawEnergyVec U

theorem energyVec_norm_sq (U : k → unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖energyVec U X‖ ^ 2 = normalizedEnergy U X := by
  have hd : 0 ≤ denom n k := by unfold denom; positivity
  simp only [energyVec, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt hd, rawEnergy_norm_sq, normalizedEnergy]
  ring

def gapEnergyVec (U : k → unitary (Matrix n n ℂ)) (κ : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] PiLp 2 (fun _ : k => HS n) :=
  ((↑(√κ)⁻¹ : ℂ)) • energyVec U

theorem gapEnergyVec_norm_sq (U : k → unitary (Matrix n n ℂ)) (κ : ℝ) (hκ : 0 ≤ κ)
    (X : Matrix n n ℂ) :
    ‖gapEnergyVec U κ X‖ ^ 2 = normalizedEnergy U X / κ := by
  simp only [gapEnergyVec, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt hκ,
    energyVec_norm_sq]
  ring

def residualVec (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] HS n :=
  normalizedVec.comp (Φ - LinearMap.id)

theorem residualVec_norm_sq (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix n n ℂ) :
    ‖residualVec Φ X‖ ^ 2 = normalizedDistSq X (Φ X) := by
  simp only [residualVec, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    norm_normalizedVec, div_pow, Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card n : ℝ)),
    normalizedDistSq]

end Papers.LowTotalDegree.BCSHalting.ALTEnergyVectors
