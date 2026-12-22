module

public import Papers.LowTotalDegree.BCSHalting.ALTFiniteExpandingPartition
public import Papers.LowTotalDegree.BCSHalting.ALTTheorem24
import Mathlib.Tactic

/-! Apply the finite expanding-partition result at the actual tracial
coordinates. A finite maximum picks a vanishing admissible damping scale;
only the original spectral gap and positivity of dimensions are used. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCoordinateExpansion

open Matrix Round Filter ALTNormalizedCoarea ALTTracialTransition ALTTracialEnergy
open TracialHilbertAction ALTGreedyWitness ALTGreedyCorrection ALTStoppedCoverage
open ALTFiniteExpandingPartition ALTTheorem24 ALTActualGapSmoothing
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Topology

variable {k d : Type} [Fintype k] [Nonempty k] [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

def damping (κ : ℝ) (n : ℕ) : ℝ := min (1 / 8) (κ / 1024) * (1 / ((n : ℝ) + 1))

def smallAlpha (κ η : ℝ) : ℝ :=
  min (1 / 3) (min (Real.exp (-η⁻¹ ^ 4) / 9)
    (min (η / 2) ((η * κ * cutoffWidth κ / 256) ^ 2 / 18)))

theorem damping_pos (κ : ℝ) (hκ : 0 < κ) (n : ℕ) : 0 < damping κ n := by
  unfold damping
  exact mul_pos (lt_min (by norm_num) (by positivity)) (by positivity)

theorem damping_bounded (κ : ℝ) (hκ : 0 < κ) (n : ℕ) :
    damping κ n ≤ 1 / 8 ∧ damping κ n ≤ κ / 1024 := by
  have hp : 0 ≤ min (1 / 8 : ℝ) (κ / 1024) := le_min (by norm_num) (by positivity)
  have h : damping κ n ≤ min (1 / 8 : ℝ) (κ / 1024) := by
    unfold damping
    have hs : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show 0 ≤ (n : ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_left hs hp).trans_eq (mul_one _)
  exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

theorem smallAlpha_pos (κ η : ℝ) (hκ : 0 < κ) (hη : 0 < η) :
    0 < smallAlpha κ η := by
  unfold smallAlpha
  have hw := cutoffWidth_pos κ hκ
  exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

theorem smallAlpha_bounds (κ α η : ℝ) (hκ : 0 < κ) (_hα : 0 ≤ α) (hη : 0 < η)
    (hSmall : α ≤ smallAlpha κ η) :
    α ≤ 1 / 3 ∧ 9 * α ≤ Real.exp (-η⁻¹ ^ 4) ∧
      α + 128 * √(2 * (9 * α)) / (κ * cutoffWidth κ) ≤ η := by
  unfold smallAlpha at hSmall
  have hM := le_min_iff.mp hSmall
  have hR := le_min_iff.mp hM.2
  have hP := le_min_iff.mp hR.2
  have hw := cutoffWidth_pos κ hκ
  let s := η * κ * cutoffWidth κ / 256
  have hs : 0 < s := by unfold s; positivity
  have h : 2 * (9 * α) ≤ s ^ 2 := by
    have hh : α ≤ s ^ 2 / 18 := hP.2
    linarith only [hh]
  have hS := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hs.le] at hS
  have hRate : 128 * √(2 * (9 * α)) / (κ * cutoffWidth κ) ≤ η / 2 := by
    apply (div_le_iff₀ (mul_pos hκ hw)).mpr
    have hh := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 128)
    unfold s at hh
    linarith only [hh]
  exact ⟨hM.1, by linarith only [hR.1], by linarith only [hRate, hP.1]⟩

theorem select_damping (Ω : Filter ℕ) (hΩ : Ω ≤ atTop) (α : ℕ → ℝ)
    (hα : Tendsto α Ω (𝓝 0)) (κ : ℝ) (hκ : 0 < κ) :
    ∃ η : ℕ → ℝ, Tendsto η Ω (𝓝 0) ∧
      (∀ i, 0 < η i ∧ η i ≤ 1 / 8 ∧ η i ≤ κ / 1024) ∧
      (∀ᶠ i in Ω, α i ≤ smallAlpha κ (η i)) := by
  classical
  let good (i n : ℕ) : Prop := n = 0 ∨ α i ≤ smallAlpha κ (damping κ n)
  let bag (i : ℕ) := (Finset.range (i + 1)).filter (good i)
  have hbag (i n : ℕ) : n ∈ bag i ↔ n ≤ i ∧ good i n := by simp [bag]
  have h0 (i : ℕ) : 0 ∈ bag i := (hbag i 0).mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  let depth (i : ℕ) := (bag i).max' ⟨0, h0 i⟩
  have hm (i : ℕ) : depth i ∈ bag i := Finset.max'_mem _ _
  have hDepth : Tendsto depth Ω atTop := by
    apply tendsto_atTop.mpr
    intro n
    have hn := hα.eventually_le_const (smallAlpha_pos κ (damping κ n) hκ (damping_pos κ hκ n))
    filter_upwards [hn, (tendsto_atTop.mp (tendsto_id.mono_left hΩ) n)] with i hi hin
    exact Finset.le_max' _ _ ((hbag i n).mpr ⟨hin, Or.inr hi⟩)
  let η := damping κ ∘ depth
  have hdamp : Tendsto (damping κ) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min (1 / 8 : ℝ) (κ / 1024))
    change Tendsto (fun n : ℕ => min (1 / 8) (κ / 1024) *
      (1 / ((n : ℝ) + 1))) atTop (𝓝 0)
    simpa only [mul_zero] using h
  refine ⟨η, hdamp.comp hDepth, fun i => ⟨damping_pos κ hκ _, damping_bounded κ hκ _⟩, ?_⟩
  filter_upwards [tendsto_atTop.mp hDepth 1] with i hi
  exact (((hbag i (depth i)).mp (hm i)).2).resolve_left (by omega)

theorem coordinateEdit_tendsto (Ω : Filter ℕ) (η : ℕ → ℝ) (hη : Tendsto η Ω (𝓝 0))
    (κ h : ℝ) : Tendsto (fun n => coordinateEdit κ (η n) h) Ω (𝓝 0) := by
  have hC : Continuous (fun x : ℝ => coordinateEdit κ x h) := by
    unfold coordinateEdit defectBound
    fun_prop
  have hT := hC.continuousAt.tendsto.comp hη
  simpa only [Function.comp_def, coordinateEdit, defectBound, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_mul, add_zero, zero_div] using hT

theorem finite_from_good_corner [Nonempty d] (U : k → unitary M) (R : M) (hR : IsProj R)
    (κ α η : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hα : 0 ≤ α)
    (hImp : Improvement U R κ α) (hRsmall : normalizedTrace (1 - R) ≤ α)
    (hη : 0 < η) (hη' : η ≤ 1 / 8) (hηκ : η ≤ κ / 1024) (hSmall : α ≤ smallAlpha κ η) :
    Nonempty (ExpandingPartition U (κ ^ 2 / 2 ^ (28 : ℕ))
      (coordinateEdit κ η (Fintype.card k))) := by
  obtain ⟨ha', he, hr⟩ := smallAlpha_bounds κ α η hκ hα hη hSmall
  obtain ⟨m, _, ⟨K⟩⟩ :=
    rank_minimal_corrected_cover U R hR κ α η hκ hκ' hα ha' hImp hRsmall hη hη' hηκ he hr
  exact actual_finite_expanding_partition U R κ α η m hκ hκ' K

theorem actual_eventual_expansion (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ) (U : k → Units dim)
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hdim : ∀ᶠ i in (↑Ω : Filter ℕ), 0 < dim i)
    (hg : ∀ x ∈ (HilbertFixedProjection.fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x) :
    ∃ β : ℕ → ℝ, Tendsto β Ω (𝓝 0) ∧
      ∀ᶠ i in (↑Ω : Filter ℕ), Nonempty
        (ExpandingPartition (fun j => U j i) (κ ^ 2 / 2 ^ (28 : ℕ)) (β i)) := by
  obtain ⟨α, hα, hαPos, hImp⟩ := projection_improvement dim Ω U κ hκ hκ' hΩ hdim hg
  obtain ⟨η, hη, hηP, hαsmall⟩ := select_damping Ω hΩ α hα κ hκ
  refine ⟨fun i => coordinateEdit κ (η i) (Fintype.card k),
    coordinateEdit_tendsto Ω η hη κ _, ?_⟩
  filter_upwards [hdim, hαsmall] with i hi hSmall
  have : Nonempty (Fin (dim i)) := Fin.pos_iff_nonempty.mp hi
  obtain ⟨R, hR, hTrace, hRi⟩ := hImp i
  obtain ⟨hpos, hη8, hηκ⟩ := hηP i
  exact finite_from_good_corner (fun j => U j i) R hR κ (α i) (η i) hκ hκ' (hαPos i).le hRi
    hTrace hpos hη8 hηκ hSmall

end Papers.LowTotalDegree.BCSHalting.ALTCoordinateExpansion
