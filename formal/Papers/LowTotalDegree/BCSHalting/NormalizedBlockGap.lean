module
public import Papers.LowTotalDegree.BCSHalting.BlockDiagonalGap
public import Papers.LowTotalDegree.BCSHalting.CenterMarkovNormalized
import Mathlib.Tactic

/-! Weighted mean for the true local normalized commutant constants,
including optional zero-rank blocks. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NormalizedBlockGap
open Matrix Finset BlockDiagonalGap UniformWordProjections CornerWordTransport
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius
variable {n Y S : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype Y] [Fintype S]
local notation "M" => Matrix n n ℂ
local notation "D" => (Fintype.card n : ℝ)

omit [DecidableEq n] in
theorem weighted_budget (rank e : Y → ℝ) (_hr : ∀ y, 0 ≤ rank y) (he : ∀ y, 0 ≤ e y) :
    (∑ y, (rank y / D) * (e y / rank y)) ≤ (∑ y, e y) / D := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro y _
  by_cases hzero : rank y = 0
  · simp [hzero, div_nonneg (he y) (by positivity : 0 ≤ D)]
  · have hh : (rank y / D) * (e y / rank y) = e y / D := by
      have hD : D ≠ 0 := by positivity
      field_simp
    rw [hh]

theorem localize_normalized {q : Y → M} (hq : Partition q)
    (v : (s : S) → (y : Y) → CornerUnitary (q y)) (E : M →ₗ[ℂ] M)
    (hEr : ∀ y X, X * q y = X → E X * q y = E X)
    (C β₁ β₂ : ℝ) (hglobal₁ : ∀ X : M,
      (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ‖X - E X‖ ^ 2 / D ≤ C * (globalDirichlet v X / D) + β₁)
    (hglobal₂ : ∀ X : M, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      E X = X → globalDirichlet v X / D ≤ β₂) :
    let rank (y : Y) := (q y).trace.re
    ∃ ρ : Y → ℝ, (∀ y, 0 ≤ ρ y) ∧ (∑ y, (rank y / D) * ρ y) ≤ β₁ + β₂ ∧
      (∀ y, 0 < rank y → ∀ X : LocalContraction (q y),
        ‖(X : M) - E X‖ ^ 2 / rank y ≤ C * (dirichlet v y X / rank y) + ρ y) ∧
      ∀ y, 0 < rank y → ∀ X : LocalContraction (q y),
        E (X : M) = (X : M) → dirichlet v y X / rank y ≤ ρ y := by
  intro rank
  have hD : 0 < D := by positivity
  have hk (y : Y) : 0 ≤ rank y := (Complex.nonneg_iff.mp ((hq.pos y).trace_nonneg)).1
  have h₁ (X : M) (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef) :
      ‖X - E X‖ ^ 2 ≤ C * globalDirichlet v X + β₁ * D := by
    have h := (div_le_iff₀ hD).mp (hglobal₁ X hl hr)
    rwa [add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hD.ne'] at h
  have h₂ (X : M) (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
      (hE : E X = X) : globalDirichlet v X ≤ β₂ * D :=
    (div_le_iff₀ hD).mp (hglobal₂ X hl hr hE)
  obtain ⟨r, hn, hs, hr₁, hr₂⟩ := localize_two hq v E hEr C (β₁ * D) (β₂ * D) h₁ h₂
  refine ⟨fun y => r y / rank y, fun y => div_nonneg (hn y) (hk y), ?_, ?_, ?_⟩
  · apply (weighted_budget (n := n) rank r hk hn).trans
    apply (div_le_iff₀ hD).mpr
    simpa only [add_mul] using hs
  · intro y hy X
    have hh := div_le_div_of_nonneg_right (hr₁ y X) hy.le
    rwa [add_div, mul_div_assoc] at hh
  · intro y hy X hE
    exact div_le_div_of_nonneg_right (hr₂ y X hE) hy.le

end Papers.LowTotalDegree.BCSHalting.NormalizedBlockGap
