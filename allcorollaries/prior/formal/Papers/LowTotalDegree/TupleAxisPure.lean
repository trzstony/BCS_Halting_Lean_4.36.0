module

public import Papers.LowTotalDegree.TupleAxisUpper
public import Papers.LowTotalDegree.TupleVerifierMass
import Mathlib.Tactic

/-! The offending-axis upper estimate on a pure vector. Its vectorization keeps
the Bob projector applied last throughout the three-step comparison. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd StrategyMatrix RevisedTensor
open BCSHalting.RecoveryDistance (prob_map)
open _root_.Papers.LowTotalDegree.Dilation
open scoped ComplexOrder

variable {G S J ι κ : Type} [Fintype G] [Fintype S] [Fintype J]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Zmat" => Matrix ι κ ℂ

omit [DecidableEq ι] [DecidableEq κ] in
private theorem rectSquare_three_axis (U V W : Zmat) :
    rectSquare (U + V + W) ≤ 3 * (rectSquare U + rectSquare V + rectSquare W) := by
  simp only [rectSquare, ← hs_norm_sq, hs_add]
  have ht : ‖hs U + hs V + hs W‖ ≤ ‖hs U‖ + ‖hs V‖ + ‖hs W‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hCS : (‖hs U‖ + ‖hs V‖ + ‖hs W‖) ^ 2 ≤ 3 * (‖hs U‖ ^ 2 + ‖hs V‖ ^ 2 + ‖hs W‖ ^ 2) := by
    nlinarith [sq_nonneg (‖hs U‖ - ‖hs V‖), sq_nonneg (‖hs V‖ - ‖hs W‖),
      sq_nonneg (‖hs U‖ - ‖hs W‖)]
  exact hsq.trans hCS

omit [DecidableEq ι] [DecidableEq κ] in
private theorem rectSquare_pair_trace (Z : Zmat) (E : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ)
    (hE : E.IsHermitian) (hQ : Q.IsHermitian) (hE₂ : E * E = E) (hQ₂ : Q * Q = Q) :
    rectSquare (E * Z * Q) = (E * Z * Q * Zᴴ).trace.re := by
  rw [rectSquare_trace_output, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ.eq, hE.eq]
  calc
    _ = (E * (Z * (Q * (Zᴴ * E)))).trace.re := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q, hQ₂]
    _ = ((Z * Q * Zᴴ) * (E * E)).trace.re := by
      rw [trace_mul_comm E]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hE₂, trace_mul_comm _ E]
      simp only [Matrix.mul_assoc]

/-- The first comparison term is exactly the mismatch with Alice's
evaluated decoded tuple, restricted to the bad word outcomes. -/
theorem axis_first_energy (Z : Zmat) (Q : POVM G κ) (hQ : IsProjPOVM Q)
    (bad : Finset G) (f : G → S) (P : POVM S ι) (hP : IsProjPOVM P) :
    (∑ g ∈ bad, rectSquare ((1 - P.effect (f g)) * Z * (Q.effect g)ᵀ)) =
      pr (hs Z) P Q (fun b g => g ∈ bad ∧ b ≠ f g) := by
  classical
  have hComp (b : S) : (1 - P.effect b) * (1 - P.effect b) = 1 - P.effect b := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hP b,
      sub_self, sub_zero]
  have h₂ (g : G) : (Q.effect g)ᵀ * (Q.effect g)ᵀ = (Q.effect g)ᵀ := by
    rw [← Matrix.transpose_mul, hQ g]
  have hTerm (g : G) :
      rectSquare ((1 - P.effect (f g)) * Z * (Q.effect g)ᵀ) =
        ∑ b ∈ univ.erase (f g), (P.effect b * Z * (Q.effect g)ᵀ * Zᴴ).trace.re := by
    rw [rectSquare_pair_trace Z _ _ (isHermitian_one.sub ((P.posSemidef _).isHermitian))
      (Q.posSemidef g).transpose.isHermitian (hComp _) (h₂ g)]
    have he := sum_erase_add univ P.effect (mem_univ (f g))
    rw [P.sum_effect] at he
    rw [← eq_sub_iff_add_eq.mpr he]
    simp only [Matrix.sum_mul, trace_sum, Complex.re_sum]
  unfold pr
  rw [Finset.sum_comm]
  have he : univ.filter (fun g : G => g ∈ bad) = bad := by ext g; simp
  rw [← he, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : g ∈ bad
  · simp only [hg, mem_filter, mem_univ, true_and, ite_true, hTerm]
    rw [← filter_ne', sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = f g
    · simp [hb]
    · simp only [ite_eq_left hb, prob_trace, coeff_hs]
      rw [trace_mul_comm Zᴴ]
  · simp [hg]

/-- For each hidden point, the actual axis mismatch restricted to the chosen
offending direction of each word is bounded by the three measurements in the
manuscript's chain. -/
theorem axis_offending_pure_upper
    (Z : Zmat) (Q : POVM G κ) (hQ : IsProjPOVM Q) (bad : Finset G) (f : G → S) (j : G → J)
    (P : POVM S ι) (B : POVM S κ) (U : J → POVM S ι)
    (hP : IsProjPOVM P) (hB : IsProjPOVM B) (hU : ∀ j, IsProjPOVM (U j)) :
    ∑ g ∈ bad, rectSquare ((1 - (U (j g)).effect (f g)) * Z * (Q.effect g)ᵀ) ≤
      3 * (pr (hs Z) P Q (fun b g => g ∈ bad ∧ b ≠ f g) +
        2 * pr (hs Z) P B (· ≠ ·) + 2 * ∑ jj, pr (hs Z) (U jj) B (· ≠ ·)) := by
  let X (g : G) := (1 - P.effect (f g)) * Z * (Q.effect g)ᵀ
  let Y (g : G) := (P.effect (f g) * Z - Z * (B.effect (f g))ᵀ) * (Q.effect g)ᵀ
  let W (g : G) := (Z * (B.effect (f g))ᵀ - (U (j g)).effect (f g) * Z) * (Q.effect g)ᵀ
  have he (g : G) : (1 - (U (j g)).effect (f g)) * Z * (Q.effect g)ᵀ =
      X g + Y g + W g := by
    simp only [X, Y, W, Matrix.sub_mul, Matrix.one_mul]
    abel
  have h₂₃ := grouped_axis_replacement_energies Z Q hQ bad f j P B U hP hB hU
  simp only [he]
  calc
    _ ≤ ∑ g ∈ bad, 3 * (rectSquare (X g) + rectSquare (Y g) + rectSquare (W g)) :=
      sum_le_sum fun g _ => rectSquare_three_axis _ _ _
    _ = 3 * (∑ g ∈ bad, rectSquare (X g) + ∑ g ∈ bad, rectSquare (Y g) +
        ∑ g ∈ bad, rectSquare (W g)) := by
      simp only [← mul_sum, sum_add_distrib]
    _ ≤ _ := by
      rw [show ∑ g ∈ bad, rectSquare (X g) = _ from axis_first_energy Z Q hQ bad f P hP]
      dsimp only [Y, W]
      linarith only [h₂₃.1, h₂₃.2]

end Papers.LowTotalDegree.Tuple
