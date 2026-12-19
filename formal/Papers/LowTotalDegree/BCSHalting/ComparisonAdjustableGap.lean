module

public import Papers.LowTotalDegree.BCSHalting.ComparisonAveraging
public import Papers.LowTotalDegree.BCSHalting.ComparisonGapScalars

/-! Scalar part of the manuscript's adjustable-soundness argument. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonAdjustableGap

open scoped BigOperators

def poly (u : ℝ) : ℝ := 2455 * u ^ 2 + 3267 * u - 4378

noncomputable def root : ℝ :=
  (Real.sqrt (3267 ^ 2 + 4 * 2455 * 4378) - 3267) / 4910

noncomputable def threshold : ℝ := (1 + root) / 2

theorem root_pos : 0 < root := by
  have h : (3267 : ℝ) < Real.sqrt (3267 ^ 2 + 4 * 2455 * 4378) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold root
  positivity

theorem poly_root : poly root = 0 := by
  have h := Real.sq_sqrt (show 0 ≤ (3267 : ℝ) ^ 2 + 4 * 2455 * 4378 by positivity)
  unfold poly root
  calc
    _ = (Real.sqrt (3267 ^ 2 + 4 * 2455 * 4378) ^ 2 -
      (3267 ^ 2 + 4 * 2455 * 4378)) / 9820 := by ring
    _ = 0 := by rw [h, sub_self, zero_div]

theorem poly_strict_of_pos {u v : ℝ} (hu : 0 ≤ u) (h : u < v) :
    poly u < poly v := by
  have ha : 0 < 2455 * (v + u) + 3267 := by linarith
  have hb := mul_pos (sub_pos.mpr h) ha
  unfold poly
  nlinarith only [hb]

theorem poly_pos_of_threshold_lt {p : ℝ} (h : threshold < p) : 0 < poly (2*p-1) := by
  have hlt : root < 2*p-1 := by unfold threshold at h; linarith
  rw [← poly_root]
  exact poly_strict_of_pos root_pos.le hlt

/-- Choose computable rational branch weights and a positive rational cap
on the repeated-game value, for any target strictly above the limiting root.
The assumed quadratic is supplied by the operator/verifier proof. -/
theorem exists_rational_parameters (target : ℝ) (ht : threshold < target)
    (ht₁ : target < 1) :
    ∃ p' α cap : ℚ, threshold < (p' : ℝ) ∧ 0 < α ∧ α < 1 ∧ 0 < cap ∧
      ∀ c l₀ l₁ τ : ℝ, l₀ ≤ 1 → l₁ ≤ 1 →
        τ ≤ Real.sqrt (cap : ℝ) → poly (2*c-1) ≤ 1920*τ →
        (1 - (α : ℝ))*c + (α : ℝ)/2*l₀ + (α : ℝ)/2*l₁ < target := by
  obtain ⟨p', hp', hpt⟩ := exists_rat_btwn ht
  have hpp : 0 < poly (2*(p' : ℝ)-1) := poly_pos_of_threshold_lt hp'
  let pad : ℝ := (target - p') / 2
  have hp₀ : 0 < (p' : ℝ) := by unfold threshold at hp'; linarith [root_pos]
  have hpad : 0 < pad := by dsimp [pad]; linarith
  obtain ⟨α, ha, hd⟩ := exists_rat_btwn hpad
  have ha' : 0 < (α : ℝ) := ha
  have ha₁ : (α : ℝ) < 1 := by dsimp [pad] at hd; linarith
  let t : ℝ := poly (2*(p' : ℝ)-1) / 1920
  have ht₀ : 0 < t := by positivity
  obtain ⟨cap, hcap, hcap'⟩ := exists_rat_btwn (sq_pos_of_pos ht₀)
  refine ⟨p', α, cap, hp', by exact_mod_cast ha', by exact_mod_cast ha₁,
    by exact_mod_cast hcap, ?_⟩
  intro c l₀ l₁ τ hl₀ hl₁ hτ hq
  have htt : Real.sqrt (cap : ℝ) < t := (Real.sqrt_lt (by positivity) ht₀.le).mpr hcap'
  have hc : c < p' := by
    by_contra! hn
    have h0 : 0 ≤ 2*(p' : ℝ)-1 := by unfold threshold at hp'; linarith [root_pos]
    have hm : poly (2*(p' : ℝ)-1) ≤ poly (2*c-1) := by
      rcases lt_or_eq_of_le (show 2*(p' : ℝ)-1 ≤ 2*c-1 by linarith) with h | h
      · exact (poly_strict_of_pos h0 h).le
      · rw [h]
    dsimp only [t] at htt
    linarith
  have h₀ := mul_le_mul_of_nonneg_left hl₀ (show 0 ≤ (α : ℝ)/2 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hl₁ (show 0 ≤ (α : ℝ)/2 by positivity)
  have h₂ := mul_lt_mul_of_pos_left hc (sub_pos.mpr ha₁)
  have h₃ := mul_nonneg ha'.le hp₀.le
  dsimp only [pad] at hd
  linarith

/-- The recovery constant scales by the largest old/new branch-weight ratio. -/
theorem recovery_weight_ratio (α c l₀ l₁ : ℝ) (ha : 0 < α) (ha₁ : α < 1)
    (hc : 0 ≤ c) (h₀ : 0 ≤ l₀) (h₁ : 0 ≤ l₁) :
    3/4*c + 1/8*l₀ + 1/8*l₁ ≤
      max (1/(4*α)) (3/(4*(1-α))) * ((1-α)*c + α/2*l₀ + α/2*l₁) := by
  let M := max (1/(4*α)) (3/(4*(1-α)))
  have hmain : 3/4 ≤ M * (1-α) := by
    have h : 3/(4*(1-α)) ≤ M := le_max_right _ _
    have hh := (div_le_iff₀ (show 0 < 4*(1-α) by linarith)).mp h
    linarith
  have hlocal : 1/8 ≤ M * (α/2) := by
    have h : 1/(4*α) ≤ M := le_max_left _ _
    have hh := (div_le_iff₀ (show 0 < 4*α by positivity)).mp h
    linarith
  have hmain' := mul_le_mul_of_nonneg_right hmain hc
  have h₀' := mul_le_mul_of_nonneg_right hlocal h₀
  have h₁' := mul_le_mul_of_nonneg_right hlocal h₁
  change _ ≤ M * _
  linarith only [hmain', h₀', h₁']

end Papers.LowTotalDegree.BCSHalting.ComparisonAdjustableGap
