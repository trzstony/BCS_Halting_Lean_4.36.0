module

public import Papers.LowTotalDegree.BCSHalting.ALTEnergyVectors
public import Papers.LowTotalDegree.BCSHalting.ALTSignedMatrixFamily
import Mathlib.Tactic

/-! ALT Theorem 2.4's two exceptional families, evaluated on actual
matrix sign sums and normalized Hilbert--Schmidt coordinates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTBadCornerBudgets

open Matrix Finset Cslib.BitString ALTMaximalBadFamily ALTSignedMatrixFamily
open ALTEnergyVectors ALTNormalizedCoarea ALTProjectionTrace EffectiveMatrixSOS
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n k I : Type} [Fintype n] [DecidableEq n] [Fintype k] [Fintype I]

structure UniformControls (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n)
    (κ β : ℝ) : Prop where
  residual : ∀ X, Contraction X → ‖residualVec Φ X‖ ≤ ‖gapEnergyVec U κ X‖ + β
  energy : ∀ X, Contraction X → normalizedEnergy U (Φ X) ≤ β ^ 2

def DistanceBad (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n) (κ α : ℝ) (P : M n) : Prop :=
  α * normalizedTrace P ≤ normalizedEnergy U P ∧
    2 * ‖gapEnergyVec U κ P‖ < ‖residualVec Φ P‖

def EnergyBad (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n) (α : ℝ) (P : M n) : Prop :=
  α ^ 2 * normalizedTrace P / 36 < normalizedEnergy U (Φ P)

omit [Fintype n] [DecidableEq n] in
theorem map_signed {V : Type} [AddCommMonoid V] [Module ℝ V]
    (T : M n →ₗ[ℝ] V) (q : I → M n) (σ : I → Bool) :
    T (signed q σ) = ∑ i, signVal (σ i) • T (q i) := by
  simp only [signed, map_sum, map_smul]

theorem distance_bad_budget (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n)
    (κ α β : ℝ) (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 ≤ β)
    (hΦ : UniformControls U Φ κ β) (q : I → M n) (hq : ∀ i, Proj (q i))
    (ho : ∀ i j, i ≠ j → q i * q j = 0) (hb : ∀ i, DistanceBad U Φ κ α (q i)) :
    (∑ i, normalizedTrace (q i)) ≤ κ * β ^ 2 / α := by
  let _ : InnerProductSpace ℝ (HS n) := InnerProductSpace.rclikeToReal ℂ (HS n)
  let _ : InnerProductSpace ℝ (PiLp 2 (fun _ : k => HS n)) :=
    InnerProductSpace.rclikeToReal ℂ (PiLp 2 (fun _ : k => HS n))
  let R := (residualVec Φ).restrictScalars ℝ
  let E := (gapEnergyVec U κ).restrictScalars ℝ
  refine WeightedCutSigns.first_exception_budget (fun i => R (q i)) (fun i => E (q i))
    (fun i => normalizedEnergy U (q i)) (fun i => normalizedTrace (q i)) α κ β
    hα hκ hβ (fun i => (hb i).1) (fun i => gapEnergyVec_norm_sq U κ hκ.le (q i)) ?_ ?_
  · intro i
    change 4 * (normalizedEnergy U (q i) / κ) ≤ ‖residualVec Φ (q i)‖ ^ 2
    rw [← gapEnergyVec_norm_sq U κ hκ.le (q i)]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖gapEnergyVec U κ (q i)‖) (hb i).2.le 2
    nlinarith
  · intro σ
    simp only [← map_signed R q σ, ← map_signed E q σ]
    exact hΦ.residual _ (contraction q hq ho σ)

theorem energy_bad_budget (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n)
    (κ α β : ℝ) (hα : 0 < α) (hΦ : UniformControls U Φ κ β)
    (q : I → M n) (hq : ∀ i, Proj (q i)) (ho : ∀ i j, i ≠ j → q i * q j = 0)
    (hb : ∀ i, EnergyBad U Φ α (q i)) :
    (∑ i, normalizedTrace (q i)) ≤ 36 * β ^ 2 / α ^ 2 := by
  let _ : InnerProductSpace ℝ (PiLp 2 (fun _ : k => HS n)) :=
    InnerProductSpace.rclikeToReal ℂ (PiLp 2 (fun _ : k => HS n))
  let E := ((energyVec U).comp Φ).restrictScalars ℝ
  refine WeightedCutSigns.second_exception_budget (fun i => E (q i))
    (fun i => normalizedTrace (q i)) α β hα ?_ ?_
  · intro i
    change _ ≤ ‖energyVec U (Φ (q i))‖ ^ 2
    rw [energyVec_norm_sq]
    exact (hb i).le
  · intro σ
    rw [← map_signed E q σ]
    change ‖energyVec U (Φ (signed q σ))‖ ^ 2 ≤ β ^ 2
    rw [energyVec_norm_sq]
    exact hΦ.energy _ (contraction q hq ho σ)

end Papers.LowTotalDegree.BCSHalting.ALTBadCornerBudgets
