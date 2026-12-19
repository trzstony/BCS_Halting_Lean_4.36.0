module

public import Papers.LowTotalDegree.BCSHalting.ALTPositiveResolventSteps
public import Papers.LowTotalDegree.BCSHalting.ALTHermitianLipschitz
public import Papers.LowTotalDegree.BCSHalting.ALTResolventAlgebra
import Mathlib.Tactic

/-! Actual self-adjoint-unitary doubling of the matrix resolvent
estimate, transporting both the input commutators and the output slices. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventDoubledSymmetry

open Matrix ALTPositiveResolventSteps ALTHermitianLipschitz SlofstraSixRows
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "DoubleMat" => Matrix (n ⊕ n) (n ⊕ n) ℂ
local notation "comm" => ALTResolventAlgebra.commutator

def doubleMat : Mat →+* DoubleMat where
  toFun X := Matrix.fromBlocks X 0 0 X
  map_one' := Matrix.fromBlocks_one
  map_mul' X Y := by rw [Matrix.fromBlocks_multiply]; simp
  map_zero' := Matrix.fromBlocks_zero
  map_add' X Y := by rw [Matrix.fromBlocks_add]; simp

theorem double_apply (X : Mat) : doubleMat X = Matrix.fromBlocks X 0 0 X := rfl

theorem double_star (X : Mat) : (doubleMat X)ᴴ = doubleMat Xᴴ := by
  simp only [double_apply, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

theorem double_smul (t : ℝ) (X : Mat) : doubleMat (t • X) = t • doubleMat X := by
  simp only [double_apply, Matrix.fromBlocks_smul, smul_zero]

theorem double_shift (lam : ℝ) (X : Mat) : doubleMat (shift lam X) = shift lam (doubleMat X) := by
  simp only [shift, map_add, double_smul, map_one]

theorem double_inv (X : Mat) (hx : IsUnit X) :
    doubleMat (Ring.inverse X) = Ring.inverse (doubleMat X) := by
  have hu := hx.map (doubleMat : Mat →+* DoubleMat)
  calc
    _ = doubleMat (Ring.inverse X) * (doubleMat X * Ring.inverse (doubleMat X)) := by
      rw [Ring.mul_inverse_cancel _ hu, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc, ← map_mul, Ring.inverse_mul_cancel _ hx, map_one, Matrix.one_mul]

theorem double_resolvent (lam : ℝ) (hL : 0 < lam) (X : Mat) (hX : X.PosSemidef) :
    doubleMat (ALTPositiveResolventSteps.resolvent lam X) =
      ALTPositiveResolventSteps.resolvent lam (doubleMat X) := by
  unfold ALTPositiveResolventSteps.resolvent
  rw [← double_shift]
  exact double_inv _ (shift_posDef lam hL X hX).isUnit

def swapUnitary (u : unitary Mat) : DoubleMat :=
  Matrix.fromBlocks 0 (u : Mat) (u : Mat)ᴴ 0

theorem swap_hermitian (u : unitary Mat) : (swapUnitary u)ᴴ = swapUnitary u := by
  simp only [swapUnitary, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_conjTranspose]

theorem swap_sq (u : unitary Mat) : swapUnitary u * swapUnitary u = 1 := by
  have hL : (u : Mat) * (u : Mat)ᴴ = 1 := Unitary.coe_mul_star_self u
  have hR : (u : Mat)ᴴ * (u : Mat) = 1 := Unitary.coe_star_mul_self u
  simp only [swapUnitary, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, hL, hR, Matrix.fromBlocks_one]

theorem comm_double (u : unitary Mat) (X : Mat) :
    comm (swapUnitary u) (doubleMat X) =
      Matrix.fromBlocks 0 (comm (u : Mat) X) (comm (u : Mat)ᴴ X) 0 := by
  unfold ALTResolventAlgebra.commutator swapUnitary
  simp only [double_apply, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, neg_zero]

theorem comm_double_slice (u : unitary Mat) (X Y : Mat) :
    comm (swapUnitary u) (doubleMat X) * doubleMat Y =
      Matrix.fromBlocks 0 (comm (u : Mat) X * Y) (comm (u : Mat)ᴴ X * Y) 0 := by
  rw [comm_double u X]
  simp only [double_apply, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]

theorem norm_sq_offDiagonal (X Y : Mat) :
    ‖Matrix.fromBlocks (0 : Mat) X Y (0 : Mat)‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  simp_rw [frobenius_sq_entries]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Complex.normSq_zero,
    Finset.sum_const_zero, zero_add, add_zero]

theorem comm_adjoint_norm (u : unitary Mat) (X : Mat) :
    ‖comm (u : Mat)ᴴ X‖ = ‖comm (u : Mat) X‖ := by
  have hL : (u : Mat) * (u : Mat)ᴴ = 1 := Unitary.coe_mul_star_self u
  have hR : (u : Mat)ᴴ * (u : Mat) = 1 := Unitary.coe_star_mul_self u
  have hLast : (u : Mat)ᴴ * (X * (u : Mat)) * (u : Mat)ᴴ = (u : Mat)ᴴ * X := by
    calc
      _ = (u : Mat)ᴴ * X * ((u : Mat) * (u : Mat)ᴴ) := by noncomm_ring
      _ = _ := by rw [hL, Matrix.mul_one]
  have he : (u : Mat)ᴴ * comm (u : Mat) X * (u : Mat)ᴴ = -comm (u : Mat)ᴴ X := by
    unfold ALTResolventAlgebra.commutator
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (u : Mat)ᴴ (u : Mat) X, hR,
      Matrix.one_mul, hLast]
    abel
  have h := congrArg (fun X : Mat => ‖X‖) he
  change ‖(↑(star u) : Mat) * comm (u : Mat) X * (↑(star u) : Mat)‖ =
    ‖-comm (u : Mat)ᴴ X‖ at h
  rw [frobenius_mul_unitary, frobenius_unitary_mul, norm_neg] at h
  exact h.symm

end Papers.LowTotalDegree.BCSHalting.ALTResolventDoubledSymmetry
