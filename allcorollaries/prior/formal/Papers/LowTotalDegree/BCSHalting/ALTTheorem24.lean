module

public import Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing
public import Papers.LowTotalDegree.BCSHalting.TracialConditionalExpectation
import Mathlib.Tactic

/-! ALT Theorem 2.4 for a genuine finite unitary tuple in the tracial
matrix ultrapower. The only movement premise is the spectral gap on
the orthogonal complement of its actual common fixed subspace. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTheorem24

open Filter Matrix
open ALTActualGapSmoothing ALTGoodCorner ALTMaximalBadFamily ALTMatrixSmoothing
open ALTTracialTransition ALTTracialEnergy ALTNormalizedCoarea ALTProjectionTrace
open TracialHilbertAction TracialConditionalExpectation TracialLimitFunctional
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

variable {k : Type} [Fintype k] [Nonempty k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem completed_nontrivial (hdim : ∀ᶠ i in (↑Ω : Filter ℕ), 0 < dim i) :
    Nontrivial (L2 dim Ω) := by
  refine ⟨⟨coeL2 dim Ω (1 : E dim Ω), coeL2 dim Ω 0, ?_⟩⟩
  intro he
  have h := congrArg (traceFun dim Ω) (coeL2_injective dim Ω he)
  rw [trace_one dim Ω hdim, TracialLimitFunctional.trace_zero] at h
  exact one_ne_zero h

theorem projection_improvement (U : k → Units dim) (κ : ℝ)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hdim : ∀ᶠ i in (↑Ω : Filter ℕ), 0 < dim i)
    (hg : ∀ x ∈ (HilbertFixedProjection.fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x) :
    ∃ α : ℕ → ℝ, Tendsto α Ω (𝓝 0) ∧ (∀ i, 0 < α i) ∧
      ∀ i, ∃ R : M (Fin (dim i)), Proj R ∧ normalizedTrace (1 - R) ≤ α i ∧
        ∀ P : M (Fin (dim i)), Proj P → P * R = P →
          normalizedEnergy (fun g => U g i) P ≤ κ * normalizedTrace P / 64 →
          ∃ F : M (Fin (dim i)), Proj F ∧
            normalizedDistSq P F ≤ (36 / κ) * normalizedEnergy (fun g => U g i) P ∧
            (1 / 3) * normalizedTrace P ≤ normalizedTrace F ∧
            normalizedTrace F ≤ (5 / 3) * normalizedTrace P ∧
            normalizedEnergy (fun g => U g i) F ≤ α i * normalizedTrace P := by
  classical
  let hNontrivial := completed_nontrivial dim Ω hdim
  obtain ⟨d, β, hd, hβ, hβ0, hβGood⟩ := exists_controls_of_gap dim Ω U κ hκ0 hκ1 hΩ hg
  let a (i : ℕ) := 8 * Real.sqrt (β i) + 1 / ((i : ℝ) + 1)
  have ha (i : ℕ) : 0 < a i := by dsimp [a]; positivity
  have hba (i : ℕ) : β i ≤ (a i) ^ 2 / 64 := by
    have h : 8 * Real.sqrt (β i) ≤ a i := by
      dsimp [a]
      exact le_add_of_nonneg_right (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * √(β i)) h 2
    rw [mul_pow, Real.sq_sqrt (hβ0 i)] at hsq
    linarith
  have hA : Tendsto a Ω (𝓝 0) := by
    have hS : Tendsto (fun i => 8 * Real.sqrt (β i)) Ω (𝓝 0) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hβ).const_mul 8
      simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using h
    have hI : Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) Ω (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hΩ
    simpa only [a, add_zero] using hS.add hI
  let good (i : ℕ) := a i ≤ 1 ∧ 0 < dim i
  let α (i : ℕ) := if good i then a i else 1
  have hα : Tendsto α Ω (𝓝 0) := hA.congr' (by
    filter_upwards [hA.eventually_le_const zero_lt_one, hdim] with i hi hdi
    exact (ite_eq_left (show good i from ⟨hi, hdi⟩)).symm)
  refine ⟨α, hα, fun i => ?_, fun i => ?_⟩
  · dsimp [α]
    split
    · exact ha i
    · exact zero_lt_one
  · by_cases hi : good i
    · let hNi : Nonempty (Fin (dim i)) := Fin.pos_iff_nonempty.mp hi.2
      rw [show α i = a i from ite_eq_left hi]
      exact coordinate_improvement (fun g => U g i) (transition (fun g => U g i) ^ d i)
        κ (a i) (β i) hκ0 hκ1 (ha i) hi.1 (hβ0 i) (hba i) (hβGood i)
        (fun P hP => smoothing_pos _ _ P (ALTProjectionThreshold.projection_pos P hP.1 hP.2))
        (fun P _ => smoothing_normalized_trace _ _ P)
    · refine ⟨0, ⟨Matrix.conjTranspose_zero, mul_zero _⟩, ?_, ?_⟩
      · rw [sub_zero, show α i = 1 from ite_eq_right hi]
        unfold normalizedTrace
        rw [Matrix.trace_one, Complex.natCast_re]
        exact div_self_le_one (Fintype.card (Fin (dim i)) : ℝ)
      · intro P _ hP _
        have hp : P = 0 := by simpa only [mul_zero] using hP.symm
        subst P
        refine ⟨0, ⟨Matrix.conjTranspose_zero, mul_zero _⟩, ?_, ?_, ?_, ?_⟩ <;>
          simp [normalizedDistSq, normalizedEnergy, ALTMatrixCoarea.energy, normalizedTrace]

end Papers.LowTotalDegree.BCSHalting.ALTTheorem24
