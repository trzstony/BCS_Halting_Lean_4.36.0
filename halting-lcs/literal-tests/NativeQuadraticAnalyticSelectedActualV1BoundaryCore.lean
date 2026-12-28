import ActualSectionMean
import NativeQuadraticAnalyticSelectedActualMeanSelectedControls
import CenterPartition
import Papers.LowTotalDegree.BCSHalting.CenterPolarFixed

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! Coefficient-uniform first-degree boundary on the unchanged
coordinate projection. The P and mixed constants depend only on the
fixed generator kinds, never on the coefficient dimension. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.CenterWalk
open Matrix Finset Filter
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized
open WeightedAlmostErgodic
open scoped BigOperators Matrix.Norms.Frobenius Topology

noncomputable section

variable {I J P V K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Fintype P] [Nonempty P]
  [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] [Fintype K] [Nonempty K]
local notation "M₀" => Matrix I I ℂ

theorem cutEnergy_eq_boundary_sq (Q : M₀) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U : unitary M₀) :
    cutEnergy Q U Q = HaltingLCSCornerBoundary.boundary Q ‖Q‖ U ^ 2 := by
  have hN : ‖Q‖ ^ 2 = (Q.trace).re := by rw [PolarCornerError.norm_sq_gram, hQ.eq, hQQ]
  rw [cutEnergy, HaltingLCSCornerBoundary.boundary, CornerLocalConjugation.comm,
    div_pow, div_pow, ← hN, Real.sqrt_sq (norm_nonneg _)]

theorem p_cutEnergy_le_relative_boundary {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (A : Atoms J I) (P₀ : P → V →+ Additive (unitary M₀)) (B : J → Bool)
    (hB : 0 < (cutProj A B).trace.re) (p : P) (a : V) :
    let W (s : P × V) := (P₀ s.1 s.2).toMul
    cutEnergy (cutProj A B) (P₀ p a).toMul (cutProj A B) ≤
      (8 * Fintype.card P : ℝ) *
        (WeightedCutBoundary.boundary (w A W) B / cutMass (μ A) B) := by
  intro W
  let Q := cutProj A B
  have hQre : 0 ≤ Q.trace.re := hB.le
  let E (q : P) (z : V) := rootEnergy (P₀ q z).toMul Q
  have hCard : 0 < (Fintype.card I : ℝ) := by positivity
  have hConj : WeightedCutBoundary.boundary (w A W) B = (𝔼 s : P × V, E s.1 s.2) / 4 := by
    simpa only [W,E,rootEnergy,div_pow,Real.sq_sqrt hCard.le] using normalized_cut_commutator A W B
  have hP := pairCoeff_bound E (fun _ _ => rootEnergy_nonneg _ _)
    (fun q z => rootEnergy_uniform b (P₀ q) Q z) p a
  rw [← hConj] at hP
  have hNorm : cutEnergy Q (P₀ p a).toMul Q =
      E p a * ((Fintype.card I : ℝ) / Q.trace.re) := by
    simp only [E, cutEnergy, CornerLocalConjugation.comm, rootEnergy, div_pow,
      Real.sq_sqrt hQre, Real.sq_sqrt hCard.le]
    field_simp [hCard.ne']
  rw [CenterPolarFixed.cutMass_normalized, hNorm]
  exact (mul_le_mul_of_nonneg_right hP (by positivity)).trans_eq (by
    change _ = 8 * (Fintype.card P : ℝ) *
      (WeightedCutBoundary.boundary (w A W) B / (Q.trace.re / (Fintype.card I : ℝ)))
    field_simp [hCard.ne'])

theorem mixed_cutEnergy_le_localLeakage {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (U : K → V → unitary M₀) (Q : M₀) (hQ : 0 < Q.trace.re)
    (hU : ∀ k, (∃ T : V →+ Additive (unitary M₀), ∀ a, U k a = (T a).toMul) ∨
      (∃ T : unitary M₀, ∀ a, U k a = T)) (s : K × V) :
    cutEnergy Q (U s.1 s.2) Q ≤
      (2 * Fintype.card K : ℝ) * localLeakage (fun s : K × V => U s.1 s.2) Q :=
  mixed_sections_uniform b U hU hQ Q s

theorem first_boundary_budget_tendsto {l : Filter ℕ} (k p : ℝ) (a b : ℕ → ℝ)
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i => Real.sqrt (k * a i + p * b i)) l (𝓝 0) := by
  have h := ((ha.const_mul k).add (hb.const_mul p)).sqrt
  simpa only [mul_zero, add_zero, Real.sqrt_zero] using h

end
end HaltingLCS.QuadraticSelected
