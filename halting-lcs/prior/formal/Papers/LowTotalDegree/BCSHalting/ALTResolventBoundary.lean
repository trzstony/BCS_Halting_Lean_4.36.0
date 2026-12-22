module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventBoundarySymmetry
public import Papers.LowTotalDegree.BCSHalting.ALTResolventDoubledSymmetry
import Mathlib.Tactic

/-! Complete actual matrix form of ALT Lemma 3.2, including the
self-adjoint doubling step for a general unitary. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventBoundary

open Matrix Finset ALTResolventBoundarySymmetry ALTResolventDoubledSymmetry ALTProjectionThreshold
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "rslv" => ALTPositiveResolventSteps.resolvent
local notation "comm" => ALTResolventAlgebra.commutator

theorem boundary (lam : ℝ) (hL : 0 < lam) (hL' : lam ≤ 1) (m : ℕ)
    (F : ℕ → Mat) (hF : ∀ i, (F i).PosSemidef) (hF₂ : ∀ i, F i * F i = F i)
    (u : unitary Mat) :
    (∑ i ∈ Finset.range m, ‖comm (u : Mat) (rslv lam (prefixSum F i)) * F i‖ ^ 2) ≤
      (292 / lam ^ 3) * ∑ i ∈ Finset.range m, ‖comm (u : Mat) (F i)‖ ^ 2 := by
  let G (i : ℕ) := doubleMat (F i)
  have hG' (i : ℕ) : G i * G i = G i := by
    change doubleMat (F i) * doubleMat (F i) = doubleMat (F i)
    rw [← map_mul, hF₂]
  have hG (i : ℕ) : (G i).PosSemidef := by
    apply projection_pos _ _ (hG' i)
    change (doubleMat (F i))ᴴ = doubleMat (F i)
    rw [double_star, (hF i).isHermitian.eq]
  have hPref (i : ℕ) : prefixSum G i = doubleMat (prefixSum F i) := by
    simp only [prefixSum, map_sum, G]
  have hD (i : ℕ) : rslv lam (prefixSum G i) = doubleMat (rslv lam (prefixSum F i)) := by
    rw [hPref, double_resolvent lam hL (prefixSum F i) (prefixSum_pos F hF i)]
  have hC (i : ℕ) : ‖comm (swapUnitary u) (G i)‖ ^ 2 = 2 * ‖comm (u : Mat) (F i)‖ ^ 2 := by
    change ‖comm (swapUnitary u) (doubleMat (F i))‖ ^ 2 = _
    rw [comm_double, norm_sq_offDiagonal, comm_adjoint_norm]
    ring
  have hS (i : ℕ) : ‖comm (u : Mat) (rslv lam (prefixSum F i)) * F i‖ ^ 2 ≤
      ‖comm (swapUnitary u) (rslv lam (prefixSum G i)) * G i‖ ^ 2 := by
    rw [hD]
    change _ ≤ ‖comm (swapUnitary u) (doubleMat _) * doubleMat _‖ ^ 2
    rw [comm_double_slice, norm_sq_offDiagonal]
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hS i)
    _ ≤ _ := boundary_symmetry lam hL hL' m G hG hG' (swapUnitary u) (swap_hermitian u) (swap_sq u)
    _ = _ := by simp only [hC, ← Finset.mul_sum]; ring

end Papers.LowTotalDegree.BCSHalting.ALTResolventBoundary
