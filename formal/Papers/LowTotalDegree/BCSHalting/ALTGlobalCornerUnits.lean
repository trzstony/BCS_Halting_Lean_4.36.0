module

public import Papers.LowTotalDegree.BCSHalting.ALTActualCornerGaps
import Mathlib.Tactic

/-! Assemble the literal good-corner pairs with the identity on the
exceptional complement. The scalar gap on each nonzero retained corner
is preserved exactly under this assembly. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGlobalCornerUnits

open Matrix Round ALTNormalizedCoarea ALTGreedyReducing
open ALTCornerGapFrame ALTActualCornerGaps CornerWordTransport
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k I : Type} [Fintype d] [DecidableEq d] [Fintype k] [Fintype I]
local notation "M" => Matrix d d ℂ

def assembled (P : I → M) (C : ∀ i, CornerUnitary (P i))
    (hO : ∀ i j, i ≠ j → P i * P j = 0) (hS : ∑ i, P i = 1) : unitary M := by
  classical
  refine ⟨∑ i, (C i).val, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (∑ i, (C i).val)ᴴ * (∑ i, (C i).val) = 1
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, ← hS]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact (C i).gram
  · intro l _ hli
    exact corner_orthogonal P C hO i l hli.symm

theorem assembled_right
    (P : I → M) (C : ∀ i, CornerUnitary (P i))
    (hO : ∀ i j, i ≠ j → P i * P j = 0) (hS : ∑ i, P i = 1) (i : I) :
    (assembled P C hO hS : M) * P i = (C i).val := by
  classical
  change (∑ l, (C l).val) * P i = _
  rw [Matrix.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact (C i).right
  · intro l _ hl
    rw [← (C l).right, Matrix.mul_assoc, hO l i hl, Matrix.mul_zero]

theorem assembled_left
    (P : I → M) (C : ∀ i, CornerUnitary (P i))
    (hO : ∀ i j, i ≠ j → P i * P j = 0) (hS : ∑ i, P i = 1) (i : I) :
    P i * (assembled P C hO hS : M) = (C i).val := by
  classical
  change P i * (∑ l, (C l).val) = _
  rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact (C i).left
  · intro l _ hl
    rw [← (C l).left, ← Matrix.mul_assoc, hO i l hl.symm, Matrix.zero_mul]

set_option maxHeartbeats 1500000 in
-- Energy congruence for the dependent family of corner completions.
theorem assembled_energy (P : I → M)
    (C : ∀ (_j : k × Bool) i, CornerUnitary (P i))
    (hO : ∀ i j, i ≠ j → P i * P j = 0) (hS : ∑ i, P i = 1) (i : I) (X : M)
    (hPX : P i * X = X) (hXP : X * P i = X) :
    normalizedEnergy (fun j => assembled P (C j) hO hS) X =
      PairEnergy (fun j => (C j i).val) X := by
  unfold normalizedEnergy ALTMatrixCoarea.energy PairEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold ALTResolventAlgebra.commutator
  let u : M := assembled P (C j) hO hS
  have hL : u * X = (C j i).val * X := by
    rw [← assembled_right P (C j) hO hS i, Matrix.mul_assoc, hPX]
  have hR : X * u = X * (C j i).val := by
    rw [← assembled_left P (C j) hO hS i, ← Matrix.mul_assoc, hXP]
  change ‖u * X - X * u‖ ^ 2 = _
  rw [hL, hR]

theorem global_corners_gap (W : k → unitary M) (κ : ℝ)
    {m : ℕ} (Z : Fin m → M) (hZ : ∀ i, IsProj (Z i))
    (hO : ∀ i j, i ≠ j → Z i * Z j = 0) (G : ∀ i, SplitGap W (Z i) κ) :
    ∃ V : k × Bool → unitary M,
      (∀ j i, (V j : M) * withComplement Z i = withComplement Z i * (V j : M)) ∧
      (∀ j, (V j : M) * (1 - ∑ i, Z i) = 1 - ∑ i, Z i) ∧
      ∀ i : Fin m, Z i ≠ 0 → ∀ X : M, Z i * X = X → X * Z i = X →
        (κ ^ 2 / 2 ^ (28 : ℕ)) *
          (‖X - (X.trace / (Z i).rank) • (Z i)‖ ^ 2 / Fintype.card d) ≤
          normalizedEnergy V X := by
  let P := withComplement Z
  obtain ⟨hP, hO', hS⟩ := complement_partition Z hZ hO
  let C (j : k × Bool) : ∀ i, CornerUnitary (P i) :=
    Fin.cases (CornerWordTransport.identity (P 0) (hP 0).1 (hP 0).2)
      (fun i => pairChoose (G i).plus (G i).minus j)
  let V (j : k × Bool) := assembled P (C j) hO' hS
  refine ⟨V, fun j i => (assembled_right P (C j) hO' hS i).trans
    (assembled_left P (C j) hO' hS i).symm, ?_, ?_⟩
  · intro j
    exact assembled_right P (C j) hO' hS 0
  · intro i hi X hZX hXZ
    have he := assembled_energy P C hO' hS i.succ X hZX hXZ
    exact ((G i).gap hi X hZX hXZ).trans_eq he.symm

end Papers.LowTotalDegree.BCSHalting.ALTGlobalCornerUnits
