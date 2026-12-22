module

public import Papers.LowTotalDegree.TupleMixedAncillas
import Mathlib.Tactic

/-! Mixed-state rejection specializes exactly to the same pure state. The
least Schmidt rank, with infinity when unattained, is monotone under a
strategy transformation preserving that vector. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix EndToEnd StrategyMatrix Cslib.Quantum
open scoped ComplexOrder Kronecker

variable {ι κ A B X Y : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B]

/-- The density of the given pure bipartite vector. -/
noncomputable def pureStateDensity (ψ : EuclideanSpace ℂ (ι × κ)) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  vecMulVec ψ.ofLp (star ψ.ofLp)

omit [Fintype ι] [Fintype κ] in
theorem pureStateDensity_pos (ψ : EuclideanSpace ℂ (ι × κ)) :
    (pureStateDensity ψ).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem pureStateDensity_trace (ψ : EuclideanSpace ℂ (ι × κ)) (hψ : ‖ψ‖ = 1) :
    (pureStateDensity ψ).trace = 1 := by
  have he : (pureStateDensity ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [pureStateDensity, trace_vecMulVec, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    exact mul_comm _ _
  exact he.trans (by simp [hψ])

theorem pureStateDensity_prob [DecidableEq ι] [DecidableEq κ]
    (ψ : EuclideanSpace ℂ (ι × κ)) (M : POVM A ι) (N : POVM B κ) (bad : A → B → Prop) :
    MixedBlock.prob (pureStateDensity ψ) M N bad = pr ψ M N bad := by
  classical
  unfold MixedBlock.prob pr
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hb : bad a b
  · simp only [hb, ite_true, POVM.prob, POVM.kronecker, pureStateDensity, mul_vecMulVec,
      trace_vecMulVec]
    rw [dotProduct_comm]
  · simp [hb]

/-- Least Schmidt rank at success threshold `p`, with infinity if there is
no achieving strategy. Canonical local bases are `Fin n` and `Fin m`. -/
noncomputable def minSchmidtRank
    (loss : (n m : ℕ) → EuclideanSpace ℂ (Fin n × Fin m) →
      (X → POVM A (Fin n)) → (Y → POVM B (Fin m)) → ℝ) (p : ℝ) : WithTop ℕ :=
  sInf {r | ∃ n m ψ M N, ‖ψ‖ = 1 ∧ r = (coeff ψ).rank ∧ loss n m ψ M N ≤ 1 - p}

variable {X' Y' A' B' : Type} [Fintype A'] [Fintype B']

/-- An exact same-state loss comparison gives the Schmidt-rank inequality,
including thresholds that are not achievable. -/
theorem minSchmidtRank_transfer
    (loss : (n m : ℕ) → EuclideanSpace ℂ (Fin n × Fin m) →
      (X → POVM A (Fin n)) → (Y → POVM B (Fin m)) → ℝ)
    (loss' : (n m : ℕ) → EuclideanSpace ℂ (Fin n × Fin m) →
      (X' → POVM A' (Fin n)) → (Y' → POVM B' (Fin m)) → ℝ)
    (C δ : ℝ) (hC : 0 ≤ C)
    (h : ∀ n m ψ M N, ‖ψ‖ = 1 →
      ∃ M' N', loss' n m ψ M' N' ≤ C * loss n m ψ M N) :
    minSchmidtRank loss' (1 - C * δ) ≤ minSchmidtRank loss (1 - δ) := by
  apply le_sInf
  intro k hk
  obtain ⟨n, m, ψ, M, N, hψ, hk, hl⟩ := hk
  obtain ⟨M', N', hl'⟩ := h n m ψ M N hψ
  apply sInf_le
  exact ⟨n, m, ψ, M', N', hψ, hk, by linarith only [hl', mul_le_mul_of_nonneg_left hl hC]⟩

end Papers.LowTotalDegree.Tuple
