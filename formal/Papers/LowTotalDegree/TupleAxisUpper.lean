module

public import Papers.LowTotalDegree.TupleComparisonVectors
public import Papers.LowTotalDegree.TupleRejectionTransfer
import Mathlib.Tactic

/-! Operator bookkeeping for the offending-coordinate test. Group by the
evaluated symbol, or by the coordinate/symbol pair, before dropping the
postselected Bob projectors. The projector is always applied last. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd StrategyMatrix RevisedTensor
open _root_.Papers.LowTotalDegree.Dilation
open scoped ComplexOrder

variable {G S J ι κ : Type} [Fintype G] [Fintype S] [Fintype J]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Zmat" => Matrix ι κ ℂ

omit [DecidableEq ι] in
/-- The full projected decomposition has exactly its original energy. -/
theorem sum_axis_projected_energy (Q : POVM G κ) (hQ : IsProjPOVM Q) (V : Zmat) :
    ∑ g, rectSquare (V * (Q.effect g)ᵀ) = rectSquare V := by
  have hH (g : G) : ((Q.effect g)ᵀ)ᴴ = (Q.effect g)ᵀ := (Q.posSemidef g).transpose.isHermitian.eq
  have hE (g : G) : (Q.effect g)ᵀ * (Q.effect g)ᵀ = (Q.effect g)ᵀ := by
    rw [← Matrix.transpose_mul, hQ g]
  have hsum : ∑ g, ((Q.effect g)ᵀ)ᴴ * (Q.effect g)ᵀ = 1 := by
    simp only [hH, hE, ← Matrix.transpose_sum, Q.sum_effect, Matrix.transpose_one]
  calc
    _ = ∑ g, rectSquare (V * ((Q.effect g)ᵀ)ᴴ) := sum_congr rfl fun g _ => by rw [hH g]
    _ = _ := by rw [right_gram_collapse, hsum, Matrix.mul_one, rectSquare_trace_output]

omit [DecidableEq ι] in
/-- Drop the subset's projected components after grouping by the label used to
select the pre-projection vector. The label may itself be a product. -/
theorem grouped_axis_projected_energy (Q : POVM G κ) (hQ : IsProjPOVM Q)
    (bad : Finset G) (f : G → S) (V : S → Zmat) :
    ∑ g ∈ bad, rectSquare (V (f g) * (Q.effect g)ᵀ) ≤ ∑ b, rectSquare (V b) := by
  classical
  have hn (b : S) (g : G) : 0 ≤ rectSquare (V b * (Q.effect g)ᵀ) := by
    simp only [rectSquare, ← hs_norm_sq]
    positivity
  calc
    _ = ∑ g ∈ bad, ∑ b, if f g = b then rectSquare (V b * (Q.effect g)ᵀ) else 0 := by
      refine sum_congr rfl fun g _ => ?_
      simp
    _ = ∑ b, ∑ g ∈ bad, if f g = b then rectSquare (V b * (Q.effect g)ᵀ) else 0 := sum_comm
    _ ≤ ∑ b, ∑ g, rectSquare (V b * (Q.effect g)ᵀ) := by
      refine sum_le_sum fun b _ => ?_
      have hb : (∑ g ∈ bad, if f g = b then rectSquare (V b * (Q.effect g)ᵀ) else 0) ≤
          ∑ g ∈ bad, rectSquare (V b * (Q.effect g)ᵀ) := by
        refine sum_le_sum fun g _ => ?_
        split_ifs
        · exact le_rfl
        · exact hn b g
      exact hb.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => hn b g))
    _ = _ := sum_congr rfl fun b _ => sum_axis_projected_energy Q hQ (V b)

set_option maxHeartbeats 800000 in
-- Elaborating both rectangular matrix comparisons with product-indexed effects.
/-- Drop Bob's local projector only after grouping using the actual symbol or
the coordinate and symbol. This is the second and third step in the manuscript,
with no commutation assumption on Bob's point measurement and global decoder. -/
theorem grouped_axis_replacement_energies
    (Z : Zmat) (Q : POVM G κ) (hQ : IsProjPOVM Q) (bad : Finset G) (f : G → S) (j : G → J)
    (P : POVM S ι) (B : POVM S κ) (U : J → POVM S ι)
    (hP : IsProjPOVM P) (hB : IsProjPOVM B) (hU : ∀ j, IsProjPOVM (U j)) :
    (∑ g ∈ bad, rectSquare ((P.effect (f g) * Z - Z * (B.effect (f g))ᵀ) *
      (Q.effect g)ᵀ)) ≤ 2 * pr (hs Z) P B (· ≠ ·) ∧
    (∑ g ∈ bad, rectSquare ((Z * (B.effect (f g))ᵀ - (U (j g)).effect (f g) * Z) *
      (Q.effect g)ᵀ)) ≤ 2 * ∑ j, pr (hs Z) (U j) B (· ≠ ·) := by
  have hf (V : POVM S ι) (hV : IsProjPOVM V) :
      ∑ b, rectSquare (V.effect b * Z - Z * (B.effect b)ᵀ) =
        2 * pr (hs Z) V B (· ≠ ·) := by
    have hh := projective_vector_disagreement Z V B hV hB
    rw [PiLp.norm_sq_eq_of_L2] at hh
    change (∑ b, ‖hs (V.effect b * Z) - hs (Z * (B.effect b)ᵀ)‖ ^ 2) = _ at hh
    simpa only [← hs_sub, hs_norm_sq, rectSquare] using hh
  have h₁ := grouped_axis_projected_energy Q hQ bad f
    (fun b => P.effect b * Z - Z * (B.effect b)ᵀ)
  rw [hf P hP] at h₁
  refine ⟨h₁, ?_⟩
  have hh := grouped_axis_projected_energy Q hQ bad (fun g => (j g, f g))
    (fun jb => Z * (B.effect jb.2)ᵀ - (U jb.1).effect jb.2 * Z)
  refine hh.trans_eq ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun jj _ => ?_
  have he (b : S) : rectSquare (Z * (B.effect b)ᵀ - (U jj).effect b * Z) =
      rectSquare ((U jj).effect b * Z - Z * (B.effect b)ᵀ) := by
    simp only [rectSquare, ← hs_norm_sq, hs_sub, norm_sub_rev]
  simp only [he, hf _ (hU jj)]

end Papers.LowTotalDegree.Tuple
