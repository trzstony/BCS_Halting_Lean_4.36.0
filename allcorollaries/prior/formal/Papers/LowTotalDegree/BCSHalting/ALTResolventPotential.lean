module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventAlgebra
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! The nonnegative trace potential used in ALT's resolvent estimate,
proved by the actual weighted Frobenius identity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventPotential

open Matrix ALTResolventAlgebra ALTProjectionThreshold
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

theorem trace_weighted_commutator (A D u : Matrix n n ℂ) (hA : Aᴴ = A) (hu : uᴴ = u)
    (hu₂ : u * u = 1) (hAD : A * D = 1) (hDA : D * A = 1) :
    Matrix.trace ((commutator u A)ᴴ * D * commutator u A * D) =
      2 * (Matrix.trace (A * u * D * u) - Fintype.card n) := by
  have h₁ : A * u * D*(u * A)*D = A * u * D * u := by
    calc
      _ = A * u * D * u*(A * D) := by noncomm_ring
      _ = _ := by rw [hAD, Matrix.mul_one]
  have h₂ : A * u * D*(A * u)*D = 1 := by
    calc
      _ = A * u*(D * A)*u * D := by noncomm_ring
      _ = _ := by rw [hDA, Matrix.mul_one, Matrix.mul_assoc A u u, hu₂, Matrix.mul_one, hAD]
  have h₃ : u * A * D*(u * A)*D = 1 := by
    calc
      _ = u*(A * D)*u*(A * D) := by noncomm_ring
      _ = _ := by rw [hAD, Matrix.mul_one, Matrix.mul_one, hu₂]
  have h₄ : Matrix.trace (u * A * D*(A * u)*D) = Matrix.trace (A * u * D * u) := by
    have he : u * A * D*(A * u)*D = u * (A * u * D) := by
      calc
        _ = u * A*(D * A)*u * D := by noncomm_ring
        _ = _ := by rw [hDA, Matrix.mul_one]; noncomm_ring
    rw [he, Matrix.trace_mul_comm u]
  simp only [ALTResolventAlgebra.commutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    hu, hA,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, h₁, h₂, h₃, h₄, Matrix.trace_one]
  ring

theorem trace_sandwich_sq (W C : Matrix n n ℂ) (hW : Wᴴ = W) :
    (Matrix.trace (Cᴴ * (W * W) * C * (W * W))).re = ‖W * C * W‖ ^ 2 := by
  rw [frobenius_sq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW]
  have he : W * (Cᴴ * W) * (W * C * W) = W * (Cᴴ * (W * W) * C * W) := by noncomm_ring
  rw [he, Matrix.trace_mul_comm W]
  rw [Matrix.mul_assoc (Cᴴ * (W * W) * C) W W]

theorem potential_nonneg (A D u : Matrix n n ℂ) (hA : Aᴴ = A) (hu : uᴴ = u)
    (hu₂ : u * u = 1) (hAD : A * D = 1) (hDA : D * A = 1) (hD : D.PosSemidef) :
    0 ≤ (Matrix.trace (A * u * D * u)).re - (Fintype.card n : ℝ) := by
  let W := CFC.sqrt D
  have hW : W.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hW₂ : W * W = D := CFC.sqrt_mul_sqrt_self D (Matrix.nonneg_iff_posSemidef.mpr hD)
  have hx := trace_sandwich_sq W (commutator u A) hW.isHermitian.eq
  rw [hW₂, trace_weighted_commutator A D u hA hu hu₂ hAD hDA] at hx
  norm_num [Complex.mul_re, Complex.sub_re] at hx
  nlinarith only [hx, sq_nonneg ‖W * commutator u A * W‖]

end Papers.LowTotalDegree.BCSHalting.ALTResolventPotential
