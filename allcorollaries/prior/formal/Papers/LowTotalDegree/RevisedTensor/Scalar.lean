module

public import Mathlib.Topology.Sion
import Mathlib.Tactic

/-! Scalar and minimax steps from Sections 4–5 of the matrix-fractions revision. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

/-- Scalar comparison on the four commuting index positions in (M15). -/
theorem four_fraction_scalar {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    b / (a + b) * (c / (c + d)) ≤ b / (a + b + c) + c / (b + c + d) := by
  have h₁ : b / (a + b + c + d) ≤ b / (a + b + c) :=
    div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)
  have h₂ : c / (a + b + c + d) ≤ c / (b + c + d) :=
    div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
  calc
    _ ≤ (b + c) / (a + b + c + d) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg ha.le (sq_nonneg c), mul_nonneg hd.le (sq_nonneg b),
        mul_nonneg hb.le (mul_nonneg ha.le hd.le),
        mul_nonneg hc.le (mul_nonneg ha.le hd.le)]
    _ ≤ _ := by rw [add_div]; exact add_le_add h₁ h₂

/-- The penalty for extending the challenger back to the singular boundary in (M10). -/
theorem regularization_penalty {s v : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (h : 0 ≤ (1 - s ^ 2) * v + s ^ 2 * (1 + s⁻¹)) : -2 * s ≤ v := by
  have hpos : 0 < 1 - s ^ 2 := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs')]
  have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hsq : s ^ 2 * (1 + s⁻¹) = s ^ 2 + s := by
    calc
      _ = s ^ 2 + s * (s * s⁻¹) := by ring
      _ = _ := by rw [hinv, mul_one]
  rw [hsq] at h
  apply le_of_mul_le_mul_left ?_ hpos
  have hfac : 0 ≤ s * ((1 + s) * (1 - 2 * s)) :=
    mul_nonneg hs.le (mul_nonneg (by linarith) (by linarith))
  nlinarith

/-- Select one maximizing regularized pair; a diagonal zero suffices, without antisymmetry. -/
theorem select_regularized_pair {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {D : Set E} (hne : D.Nonempty) (hcv : Convex ℝ D) (hc : IsCompact D) (f : E → E → ℝ)
    (hdiag : ∀ x ∈ D, f x x = 0)
    (hcontq : ∀ p ∈ D, ContinuousOn (fun q => f q p) D)
    (hcontp : ∀ q ∈ D, ContinuousOn (f q) D)
    (hcvq : ∀ p ∈ D, ConvexOn ℝ D (fun q => f q p))
    (hccp : ∀ q ∈ D, ConcaveOn ℝ D (f q)) :
    ∃ p ∈ D, ∀ q ∈ D, 0 ≤ f q p := by
  obtain ⟨q₀, hq₀, p, hp, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn (f := f) hne hcv hc
      (fun p hp => (hcontq p hp).lowerSemicontinuousOn)
      (fun p hp => (hcvq p hp).quasiconvexOn)
      hcv hne hc
      (fun q hq => (hcontp q hq).upperSemicontinuousOn)
      (fun q hq => (hccp q hq).quasiconcaveOn)
  refine ⟨p, hp, fun q hq => ?_⟩
  simpa only [hdiag q₀ hq₀] using hsaddle q hq q₀ hq₀

/-- Recover a uniform lower bound at every challenger, without boundary continuity. -/
theorem extend_challenger {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    {f : E → ℝ} (hf : ConvexOn ℝ K f) {q q₀ : E} (hq : q ∈ K) (hq₀ : q₀ ∈ K)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (h0 : f q₀ ≤ 1 + s⁻¹)
    (hreg : 0 ≤ f ((1 - s ^ 2) • q + s ^ 2 • q₀)) :
    -2 * s ≤ f q := by
  have ha : 0 ≤ 1 - s ^ 2 := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs')]
  have hb : 0 ≤ s ^ 2 := sq_nonneg s
  have hc := hf.2 hq hq₀ ha hb (by ring : (1 - s ^ 2) + s ^ 2 = 1)
  simp only [smul_eq_mul] at hc
  apply regularization_penalty hs hs'
  exact hreg.trans (hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 hb)))

/-- The selected pair retains mass, using the singleton challenger in (M10). -/
theorem selected_mass {s m : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4) (hm : m ≤ 1)
    (h : m / 2 + s⁻¹ * (1 - m) - 2 * s ≤ m) : 1 - s ≤ m := by
  have h' := mul_le_mul_of_nonneg_left h hs.le
  have heq : s * (s⁻¹ * (1 - m)) = 1 - m := by
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hh : 1 - m ≤ s * (m / 2 + 2 * s) := by
    rw [mul_sub, mul_add, heq] at h'
    linarith
  have hb : m / 2 + 2 * s ≤ 1 := by linarith
  linarith [hh.trans (mul_le_mul_of_nonneg_left hb hs.le)]

/-- Numerical separation of the outer bounds after the matrix estimates (M14)–(M16). -/
theorem outer_bounds_incompatible {outer middle norm₂ norm₃ : ℝ}
    (hlower : (480 : ℝ) / 1000 < outer)
    (hpartition : 2 * outer + middle = norm₃)
    (hmiddle : norm₂ ^ 2 / 8 ≤ middle)
    (h₂ : 1 - 2 * (1 / 100000 : ℝ) ≤ norm₂) (h₃ : norm₃ ≤ 1) : False := by
  have hpos : 0 ≤ norm₂ + (1 - 2 * (1 / 100000 : ℝ)) := by linarith
  have hsquare := mul_nonneg (sub_nonneg.mpr h₂) hpos
  norm_num at hsquare hlower
  nlinarith

end Papers.LowTotalDegree.RevisedTensor
