module

public import Papers.LowTotalDegree.BCSHalting.BlockDiagonalEnergy
public import Papers.LowTotalDegree.BCSHalting.ALTEnergyVectors
public import Papers.LowTotalDegree.BCSHalting.EffectiveConjugationError
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
import Mathlib.Tactic

/-! Coordinate diagonal signs detect the off-diagonal part. This is the
finite estimate used to identify the commutant of the internal diagonal
algebra in ALT Corollary 5.1. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTDiagonalSeparation

open Matrix Finset EffectiveMatrixSOS UniformWordProjections BlockDiagonalEnergy
open Cslib.BitString EffectiveConjugationError ALTProjectionThreshold
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder BigOperators

variable {n j : Type} [Fintype n] [DecidableEq n] [Fintype j]

local notation "Mat" => Matrix n n ℂ

def pinch (E : j → Mat) (X : Mat) : Mat := ∑ i, E i * X * E i

def diagSign (E : j → Mat) (σ : j → Bool) : Mat := weighted E (fun i => signVal (σ i))

theorem diagSign_isSymmetry (E : j → Mat) (hE : Partition E) (σ : j → Bool) :
    (diagSign E σ)ᴴ = diagSign E σ ∧ diagSign E σ * diagSign E σ = 1 := by
  refine ⟨(weighted_hermitian hE _).eq, ?_⟩
  unfold diagSign
  rw [weighted_square hE]
  simp only [signVal_sq, one_smul, hE.sum_eq]

theorem pinch_loss_bound (E : j → Mat) (hE : Partition E) (X : Mat) :
    ‖X - pinch E X‖ ^ 2 ≤ ∑ i, ‖X * E i - E i * X‖ ^ 2 := by
  let Y (i : j) := (X * E i - E i * X) * E i
  have hY (i : j) : Y i * E i = Y i := by
    unfold Y
    rw [Matrix.mul_assoc, hE.idem]
  have h : X - pinch E X = ∑ i, Y i := by
    simp only [Y, Matrix.sub_mul, Matrix.mul_assoc X, hE.idem, Finset.sum_sub_distrib, pinch,
      ← Matrix.mul_sum, hE.sum_eq, Matrix.mul_one]
  rw [h, energy_sum hE Y hY]
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _)
      (right_contraction (E i) _ (by
        rw [(hE.pos i).isHermitian.eq, hE.idem]
        obtain ⟨hQ, hQ₂⟩ := complement_projection (E i) (hE.pos i).isHermitian.eq (hE.idem i)
        exact projection_pos (1 - E i) hQ hQ₂)) 2

def commRight (X : Mat) : Mat →ₗ[ℝ] HS n :=
  (EffectiveMatrixSOS.vec : Mat →ₗ[ℂ] HS n).restrictScalars ℝ ∘ₗ
    { toFun := fun Y => X * Y - Y * X
      map_add' := by intro A B; simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := by
        intro r A
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub] }

open Classical in
theorem sign_average_comm_sq (E : j → Mat) (X : Mat) :
    (𝔼 σ : j → Bool, ‖X * diagSign E σ - diagSign E σ * X‖ ^ 2) =
      ∑ i, ‖X * E i - E i * X‖ ^ 2 := by
  let _ : InnerProductSpace ℝ (HS n) := InnerProductSpace.rclikeToReal ℂ (HS n)
  have hnorm (Y : Mat) : ‖commRight X Y‖ = ‖X * Y - Y * X‖ := by
    change ‖EffectiveMatrixSOS.vec (X * Y - Y * X)‖ = _
    exact norm_vec _
  simp_rw [← hnorm, diagSign, weighted, map_sum, map_smul,
    expect_norm_sum_signVal_smul_sq]

theorem exists_diagonal_sign_detects (E : j → Mat) (hE : Partition E) (X : Mat) :
    ∃ σ : j → Bool,
      (diagSign E σ)ᴴ = diagSign E σ ∧ diagSign E σ * diagSign E σ = 1 ∧
      ‖X - pinch E X‖ ^ 2 ≤ ‖X * diagSign E σ - diagSign E σ * X‖ ^ 2 := by
  classical
  obtain ⟨σ, _, hMax⟩ := exists_max_image Finset.univ
    (fun σ : j → Bool => ‖X * diagSign E σ - diagSign E σ * X‖ ^ 2) Finset.univ_nonempty
  obtain ⟨hStar, hUnit⟩ := diagSign_isSymmetry E hE σ
  refine ⟨σ, hStar, hUnit, (pinch_loss_bound E hE X).trans ?_⟩
  rw [← sign_average_comm_sq E X]
  rw [← Fintype.expect_const (ι := j → Bool) (‖X * diagSign E σ - diagSign E σ * X‖ ^ 2)]
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ρ _ => hMax ρ (Finset.mem_univ _)))
    (by positivity)

end Papers.LowTotalDegree.BCSHalting.ALTDiagonalSeparation
