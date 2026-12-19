module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyDefectSum
public import Papers.LowTotalDegree.BCSHalting.ALTGreedyReducing
import Mathlib.Tactic

/-! The actual projection partition of ALT Theorem 4.3 before its final
small-corner correction (Lemma 4.2). The approximation has one summable
error per block, uniform for every lower half-rank projection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTAlmostExpanding

open Matrix Round ALTNormalizedCoarea ALTGreedyCorrection ALTLowThreshold ALTGreedyClip
open ALTGreedyIntertwine ALTGreedyDefectSum ALTGreedyReducing
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty d] [Nonempty k]
local notation "M" => Matrix d d ℂ

theorem defect_nonneg (U W : k → unitary M) (V : M) : 0 ≤ defect U W V := by
  unfold defect
  positivity

theorem actual_almost_expanding (U : k → unitary M) (R : M) (κ α η : ℝ)
    (m : ℕ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (K : CorrectedFamily U R κ α η m) :
    let Q := fun i => (K.partialIsometries i)ᴴ * K.partialIsometries i
    ∃ W : k → unitary M, ∃ ξ : Fin m → ℝ,
      (∀ j i, (W j : M) * withComplement Q i = withComplement Q i * (W j : M)) ∧
      (∑ j, ‖(U j : M) - (W j : M)‖ ^ 2 / Fintype.card d) ≤
        38400 * (Fintype.card k : ℝ) * η ^ 2 ∧
      (∀ i, 0 ≤ ξ i) ∧
      (∑ i, ξ i) ≤ 86400 * η ^ 2 + 6 * (κ / 512)⁻¹ ^ 2 * η ∧
      ∀ (i : Fin m) (P : M), IsProj P → P ≤ Q i → 2 * P.rank ≤ (Q i).rank →
        (κ / 1024) * normalizedTrace P - ξ i ≤ normalizedEnergy W P := by
  obtain ⟨W, hW, hEdit⟩ := corrected_reducing_tuple U R κ α η m K
  let V := K.partialIsometries
  let ξ (i : Fin m) := defect U W (V i) +
    2 * normalizedTrace ((1 - lowCut (K.states i.val).val (κ / 512)) *
      (V i * (V i)ᴴ))
  have hE : (∑ j, ‖(U j : M) - (W j : M)‖ ^ 2 / Fintype.card d) ≤
      38400 * (Fintype.card k : ℝ) * η ^ 2 := by
    refine hEdit.trans ?_
    have he := mul_le_mul_of_nonneg_left K.energy
      (by positivity : 0 ≤ 32 * (Fintype.card k : ℝ))
    exact he.trans_eq (by ring)
  refine ⟨W, ξ, hW, hE, ?_, ?_, ?_⟩
  · intro i
    have he := escaped_trace_nonneg
      (lowCut (K.states i.val).val (κ / 512)) (V i * (V i)ᴴ)
      (lowCut_isProj _ (K.states i.val).property.isHermitian _) (K.projections i).2
    exact add_nonneg (defect_nonneg U W (V i)) (mul_nonneg (by norm_num) he)
  · have h := corrected_defect_sum U W R κ α η m hκ K
    change (∑ i, ξ i) ≤ _ at h
    have he := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 / (Fintype.card k : ℝ))
    have hk : (Fintype.card k : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have he' : (2 / (Fintype.card k : ℝ)) *
        (38400 * (Fintype.card k : ℝ) * η ^ 2) = 76800 * η ^ 2 := by
      field_simp
      ring
    rw [he'] at he
    linarith only [h, he]
  · intro i P hP hPQ hRank
    exact corrected_almost_expansion U W R κ α η m hκ.le hκ' K i P hP hPQ hRank

end Papers.LowTotalDegree.BCSHalting.ALTAlmostExpanding
