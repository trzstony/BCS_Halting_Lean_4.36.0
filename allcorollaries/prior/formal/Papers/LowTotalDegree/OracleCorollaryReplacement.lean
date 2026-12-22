module

public import Papers.LowTotalDegree.OracleCorollaryEffects
public import Papers.LowTotalDegree.RevisedTensor.DilationReplacement
public import Papers.LowTotalDegree.BCSHalting.FreshDilation
import Mathlib.Tactic

/-! State-preserving square-root replacement for the one-query protocol.
Using square-root amplitudes directly gives the manuscript's estimate
without introducing or discarding a dilation ancilla. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum RevisedTensor
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J A C X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype C]
  [DecidableEq I] [DecidableEq J]

local notation "D" => Matrix (I × J) (I × J) ℂ

/-- Hilbert–Schmidt amplitude on the original density operator. Its columns
are precisely the vector amplitudes of a canonical purification. -/
noncomputable def actionEnergy (ρ K : D) : ℝ :=
  rectSquare (K * CFC.sqrt ρ)

theorem actionEnergy_trace {ρ : D} (hρ : ρ.PosSemidef) (K : D) :
    actionEnergy ρ K = ((Kᴴ * K) * ρ).trace.re := by
  let S := CFC.sqrt ρ
  have hS : Sᴴ = S := ((CFC.sqrt_nonneg ρ).posSemidef.isHermitian).eq
  have hS₂ : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  change ((K * S)ᴴ * (K * S)).trace.re = _
  rw [Matrix.conjTranspose_mul, hS]
  have he : S * Kᴴ * (K * S) = S * ((Kᴴ * K) * S) := by simp only [mul_assoc]
  rw [he, Matrix.trace_mul_comm S, Matrix.mul_assoc (Kᴴ * K) S S, hS₂]

/-- Exact norm-square identity for the grouped transcript effect and an
arbitrary local outcome amplitude. -/
theorem grouped_amplitude_trace {ρ : D} (hρ : ρ.PosSemidef)
    (R : Matrix I I ℂ) (hR : 0 ≤ R) (K : Matrix J J ℂ) :
    actionEnergy ρ (CFC.sqrt R ⊗ₖ K) = born ρ R (Kᴴ * K) := by
  rw [actionEnergy_trace hρ, born, Matrix.conjTranspose_kronecker,
    (CFC.sqrt_nonneg R).posSemidef.isHermitian.eq,
    ← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self R hR]

/-- On the same mixed state, restricting Alice to the rejection effect
cannot increase the norm used to compare Bob's two amplitudes. -/
theorem grouped_amplitude_contracts {ρ : D} (hρ : ρ.PosSemidef)
    (R : Matrix I I ℂ) (hR : 0 ≤ R) (hR' : R ≤ 1) (K : Matrix J J ℂ) :
    actionEnergy ρ (CFC.sqrt R ⊗ₖ K) ≤ actionEnergy ρ ((1 : Matrix I I ℂ) ⊗ₖ K) := by
  rw [grouped_amplitude_trace hρ R hR]
  have hc := grouped_amplitude_trace hρ (1 : Matrix I I ℂ) zero_le_one K
  rw [CFC.sqrt_one] at hc
  rw [hc]
  exact born_mono hρ hR (Matrix.posSemidef_conjTranspose_mul_self K).nonneg hR' le_rfl

/-- The grouped rejection probability is precisely the squared norm of all
rejecting amplitudes, with the coin weights and the original state. -/
theorem rejection_amplitudes {ρ : D} (hρ : ρ.PosSemidef) (w : C → ℝ) (x : C → X)
    (R : C → A → Matrix I I ℂ) (hR : ∀ c a, 0 ≤ R c a)
    (B : X → A → Matrix J J ℂ) (hB : ∀ ξ a, 0 ≤ B ξ a) :
    (∑ c, w c * ∑ a, actionEnergy ρ (CFC.sqrt (R c a) ⊗ₖ CFC.sqrt (B (x c) a))) =
      rejection ρ w x R B := by
  unfold rejection
  refine sum_congr rfl fun c _ => ?_
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [grouped_amplitude_trace hρ _ (hR c a),
    (CFC.sqrt_nonneg (B (x c) a)).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ (hB _ _)]

set_option maxHeartbeats 600000 in
-- Compare two weighted arrays of Kronecker amplitudes.
/-- The manuscript's one-query replacement inequality as an actual
state-preserving inequality, before putting in the line-test bound. -/
theorem sqrt_rejection_replacement {ρ : D} (hρ : ρ.PosSemidef)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (x : C → X)
    (R : C → A → Matrix I I ℂ) (hR : ∀ c a, 0 ≤ R c a) (hR' : ∀ c a, R c a ≤ 1)
    (B Q : X → A → Matrix J J ℂ) (hB : ∀ ξ a, 0 ≤ B ξ a) (hQ : ∀ ξ a, 0 ≤ Q ξ a) :
    √(rejection ρ w x R Q) ≤ √(rejection ρ w x R B) +
      √(∑ c, w c * ∑ a, actionEnergy ρ ((1 : Matrix I I ℂ) ⊗ₖ
        (CFC.sqrt (Q (x c) a) - CFC.sqrt (B (x c) a)))) := by
  let S := CFC.sqrt ρ
  let F := fun c a => (CFC.sqrt (R c a) ⊗ₖ CFC.sqrt (B (x c) a)) * S
  let G := fun c a => (CFC.sqrt (R c a) ⊗ₖ (CFC.sqrt (Q (x c) a) -
    CFC.sqrt (B (x c) a))) * S
  let H := fun c a => (CFC.sqrt (R c a) ⊗ₖ CFC.sqrt (Q (x c) a)) * S
  have hFG c a : F c a + G c a = H c a := by
    have hh : CFC.sqrt (B (x c) a) + (CFC.sqrt (Q (x c) a) -
        CFC.sqrt (B (x c) a)) = CFC.sqrt (Q (x c) a) := by abel
    unfold F G H
    rw [← Matrix.add_mul, ← Matrix.kronecker_add, hh]
  have htri := rectSquare_weighted_triangle w hw F G
  simp only [hFG] at htri
  change √(∑ c, w c * ∑ a, rectSquare (H c a)) ≤
    √(∑ c, w c * ∑ a, rectSquare (F c a)) + √(∑ c, w c * ∑ a, rectSquare (G c a)) at htri
  have hBtrace : (∑ c, w c * ∑ a, rectSquare (F c a)) = rejection ρ w x R B :=
    rejection_amplitudes hρ w x R hR B hB
  have hQtrace : (∑ c, w c * ∑ a, rectSquare (H c a)) = rejection ρ w x R Q :=
    rejection_amplitudes hρ w x R hR Q hQ
  rw [hBtrace, hQtrace] at htri
  have hcost :
      (∑ c, w c * ∑ a, rectSquare (G c a)) ≤
        ∑ c, w c * ∑ a, actionEnergy ρ ((1 : Matrix I I ℂ) ⊗ₖ
          (CFC.sqrt (Q (x c) a) - CFC.sqrt (B (x c) a))) := by
    refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hw c)
    refine sum_le_sum fun a _ => ?_
    exact grouped_amplitude_contracts hρ (R c a) (hR c a) (hR' c a)
      (CFC.sqrt (Q (x c) a) - CFC.sqrt (B (x c) a))
  exact htri.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hcost))


end Papers.LowTotalDegree.OracleCorollary
