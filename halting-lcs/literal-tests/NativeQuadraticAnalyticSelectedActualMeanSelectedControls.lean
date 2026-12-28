import ActualMeanPolarEdit
import ActualSectionMean
import NativeQuadraticAnalyticSelectedActualSelectedBlock

set_option autoImplicit false

/-! Step 4 in the normalized actual corners: the same polar family used
for the two-sided local energy also satisfies the normalized column
bounds charged during the single block selection. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open Matrix Finset Filter Cslib.BitString
open CornerWordTransport CenterRankClassAlgebra CenterRankExpectation
open UniformWordProjections UniformWordMatrix EffectiveMatrixSOS
open BlockDiagonalGap PolarCornerBothSides
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder Topology Classical

noncomputable section

variable {I J Y S : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Fintype Y] [Fintype S] [Nonempty S]
local notation "M₀" => Matrix I I ℂ
local notation "D" => (Fintype.card I : ℝ)

def localLeakage (U : S → unitary M₀) (Q : M₀) : ℝ :=
  𝔼 s, cutEnergy Q (U s) Q

omit [Nonempty I] [Nonempty S] in
theorem localLeakage_nonneg (U : S → unitary M₀) (Q : M₀) : 0 ≤ localLeakage U Q :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 1500000 in
theorem actual_finite_selected_controls
    (n r : J → ℕ) [∀ j, NeZero (r j)] (T : CenterMaskedRankModel.Model n r ≃⋆ₐ[ℂ] M₀)
    {q : Y → M₀} (hq : Partition q)
    (hMem : ∀ y, q y ∈ rankAlgebra n r T)
    (U : S → unitary M₀) (C β₁ β₂ : ℝ) (hC : 0 ≤ C) (_hβ₂ : 0 ≤ β₂)
    (hNear : ∀ X : M₀, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ‖X - ambient n r T X‖ ^ 2 / D ≤ C * meanEnergy U X + β₁)
    (hRev : ∀ X : M₀, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ambient n r T X = X → meanEnergy U X ≤ β₂) :
    ∃ (v : ∀ _s : S, ∀ y, CornerUnitary (q y)) (ρ : Y → ℝ),
      (∀ y, 0 ≤ ρ y) ∧
      (∑ y, ((q y).trace.re / D) * (ρ y + localLeakage U (q y))) ≤
        β₁ + 2 * β₂ + (C + 1) * (8 * Real.sqrt β₂) ∧
      (∀ y, 0 < (q y).trace.re → ∀ s,
        (‖(U s : M₀) * q y - (v s y).val‖ / Real.sqrt (q y).trace.re) ^ 2 ≤
          cutEnergy (q y) (U s) (q y)) ∧
      (∀ y, 0 < (q y).trace.re → ∀ X : LocalContraction (q y),
        ‖X.val - ambient n r T X.val‖ ^ 2 / (q y).trace.re ≤
          C * (𝔼 s, cutEnergy (q y) (v s y).val X.val) + ρ y) ∧
      ∀ y, 0 < (q y).trace.re → ∀ X : LocalContraction (q y),
        ambient n r T X.val = X.val → (𝔼 s, cutEnergy (q y) (v s y).val X.val) ≤ ρ y := by
  have hSigned (σ : Y → Bool) : meanEnergy U (weighted q (fun y => signVal (σ y))) ≤ β₂ := by
    have ⟨hl, hr⟩ := weighted_contraction hq (fun y => signVal (σ y))
      (fun y => (signVal_sq (σ y)).le)
    apply hRev _ hl hr
    apply ambient_fix
    unfold weighted
    apply sum_mem
    intro y _
    change ((signVal (σ y) : ℝ) : ℂ) • q y ∈ rankAlgebra n r T
    exact (rankAlgebra n r T).smul_mem (hMem y) _
  obtain ⟨v,V,hV,hLocal,hMean,hCost⟩ := actual_mean_polar_edit hq U β₂ hSigned
  obtain ⟨ρ,hρ,hsum,h₁,h₂⟩ := localize_actual_mean n r T hq hMem v U V hV C β₁ β₂ hC hNear hRev
  have hLeak : (∑ y, ((q y).trace.re / D) * localLeakage U (q y)) ≤ β₂ := by
    apply le_trans _ hMean
    rw [Finset.expect_sum_comm]
    apply sum_le_sum
    intro y _
    rw [localLeakage, Finset.mul_expect]
    apply Finset.expect_le_expect
    intro s _
    have htrace : 0 ≤ (q y).trace.re := (Complex.nonneg_iff.mp (hq.pos y).trace_nonneg).1
    rw [cutEnergy, CornerLocalConjugation.comm, norm_derivative, div_pow, div_pow,
      Real.sq_sqrt htrace, Real.sq_sqrt (by positivity : 0 ≤ D)]
    by_cases h : (q y).trace.re = 0
    · simp [h]; positivity
    · apply le_of_eq
      field_simp
  refine ⟨v,ρ,hρ,?_,?_,h₁,h₂⟩
  · simp_rw [mul_add, sum_add_distrib]
    have hC' := mul_le_mul_of_nonneg_left hCost (by positivity : 0 ≤ C + 1)
    linarith only [hsum,hLeak,hC']
  · intro y hy s
    rw [cutEnergy, CornerLocalConjugation.comm, div_pow, div_pow]
    exact div_le_div_of_nonneg_right (hLocal s y) (sq_nonneg _)

end
end HaltingLCS.QuadraticSelected
