module
public import Papers.LowTotalDegree.BCSHalting.CenterUniformCompression
public import Papers.LowTotalDegree.BCSHalting.CenterExpandingPartitionSequence
public import Papers.LowTotalDegree.BCSHalting.ALTSmoothingControl
import Mathlib.Tactic

/-! The ambient smoothing estimates transfer to the actual center walk,
with additive slack equal to its accumulated compression error. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterWalkControls
open Matrix Finset CenterSignRounding CenterCoefficientBall CenterMarkovNormalized
open CenterWalkSmoothing CenterWalkPowerBridge CenterUniformCompression CenterWalkEnergy
open ALTMatrixSmoothing ALTNormalizedCoarea ALTBadCornerBudgets ALTSignedMatrixFamily
open ALTEnergyVectors ALTSmoothingControl WeightedCutHilbert
open scoped Matrix.Norms.Frobenius Topology ComplexOrder

variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S] [Nonempty S] [Nonempty n]
local notation "M" => Matrix n n ℂ

omit [Nonempty S] [Nonempty n] in
theorem energy_eq (A : Atoms J n) (U : S → unitary M) (f : J → ℝ) :
    WeightedCoareaEnergy.energy (w A U) f = normalizedEnergy U (form A f) := by
  rw [energy_lazy, Fintype.expect_eq_sum_div_card]
  unfold normalizedEnergy denom ALTMatrixCoarea.energy
  ring

omit [Nonempty n] in
theorem measure_norm_eq (A : Atoms J n) (f : J → ℝ) :
    ‖measureVector (μ A) f‖ = ‖form A f‖ / Real.sqrt (Fintype.card n) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have hμ (j : J) : 0 ≤ μ A j := div_nonneg (weight_nonneg A j) (by positivity)
  rw [measureVector_norm_sq _ _ hμ,
    div_pow, Real.sq_sqrt (by positivity), norm_sq_form, sum_div]
  exact sum_congr rfl fun j _ => by
    change weight A j / (Fintype.card n : ℝ) * f j ^ 2 = weight A j * f j ^ 2 / _
    ring

omit [Nonempty n] in
theorem form_contractive (A : Atoms J n) (f : J → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    Contraction (form A f) := by
  let g j := Real.sqrt (1 - f j ^ 2)
  have hg (j : J) : 0 ≤ 1 - f j ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (f j)) (hf j) 2
    rw [sq_abs, one_pow] at h
    linarith
  have h : 1 - (form A f)ᴴ * form A f = (form A g)ᴴ * form A g := by
    rw [(form_hermitian A f).eq, (form_hermitian A g).eq, form_mul, form_mul,
      ← form_one A, form_sub]
    congr 1
    funext j
    change 1 - f j * f j = Real.sqrt (1 - f j ^ 2) * Real.sqrt (1 - f j ^ 2)
    rw [Real.mul_self_sqrt (hg j)]
    ring
  unfold Contraction
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem controls_transfer (A : Atoms J n) (U : S → unitary M) (k : ℕ)
    {κ β e : ℝ} (_hκ : 0 < κ) (hβ : 0 ≤ β) (_he : 0 ≤ e)
    (h : UniformControls U (transition U ^ k) κ β)
    (hU : ∀ f : J → ℝ, (∀ j, |f j| ≤ 1) → defect A U f ≤ e)
    (f : J → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    ‖measureVector (μ A) (f - (walk A U ^ k) f)‖ ≤
      ‖(Real.sqrt κ)⁻¹ • energyVector (w A U) f‖ + (β + k * e) ∧
      ‖energyVector (w A U) ((walk A U ^ k) f)‖ ^ 2 ≤ (β + k * e) ^ 2 := by
  let X := form A f
  let Y := form A ((walk A U ^ k) f)
  let Z := (transition U ^ k) X
  let d : ℝ := Real.sqrt (Fintype.card n)
  have hd : 0 < d := by dsimp [d]; positivity
  have diff : ‖Y - Z‖ / d ≤ (k : ℝ) * e := by
    apply (div_le_iff₀ hd).mpr
    have hp (g : J → ℝ) (hg : ∀ j, |g j| ≤ 1) := (div_le_iff₀ hd).mp (hU g hg)
    convert norm_transfer A U (e * d) hp k f hf using 1; ring
  have normEnergy (g : J → ℝ) : ‖energyVector (w A U) g‖ = ‖energyVec U (form A g)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [energyVector_norm_sq _ _ (w_nonneg A U), energyVec_norm_sq, energy_eq]
  have ha := h.residual X (form_contractive A f hf)
  have hEn := h.energy X (form_contractive A f hf)
  have ha' : ‖Z - X‖ / d ≤ ‖gapEnergyVec U κ X‖ + β := by
    simpa only [residualVec, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      EffectiveMatrixSOS.norm_normalizedVec, Z, d] using ha
  have hb : ‖energyVec U Z‖ ≤ β := by
    apply (sq_le_sq₀ (norm_nonneg _) hβ).mp
    rw [energyVec_norm_sq]
    exact hEn
  constructor
  · rw [measure_norm_eq, show f - (walk A U ^ k) f =
      (fun j => f j - ((walk A U ^ k) f) j) from rfl, ← form_sub]
    change ‖X - Y‖ / d ≤ _
    have hh := div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub X Z Y) hd.le
    rw [add_div, norm_sub_rev X Z, norm_sub_rev Z Y] at hh
    have hEq : ‖(Real.sqrt κ)⁻¹ • energyVector (w A U) f‖ = ‖gapEnergyVec U κ X‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        normEnergy]
      simp only [gapEnergyVec, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), X]
    rw [hEq]
    linarith only [hh, ha', diff]
  · rw [normEnergy]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hc := energyVec_le_norm U (Y - Z)
    rw [EffectiveMatrixSOS.norm_normalizedVec, map_sub] at hc
    have ht := norm_sub_le_norm_sub_add_norm_sub (energyVec U Y) (energyVec U Z) 0
    simp only [sub_zero] at ht
    change ‖energyVec U (form A ((walk A U ^ k) f))‖ ≤ _
    change ‖energyVec U Y‖ ≤ _
    linarith only [hc, ht, hb, diff]

end Papers.LowTotalDegree.BCSHalting.CenterWalkControls
