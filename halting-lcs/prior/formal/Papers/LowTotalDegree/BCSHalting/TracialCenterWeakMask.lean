module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterCanonicalSign
public import Papers.LowTotalDegree.BCSHalting.TracialCenterMajorityNear
public import Papers.LowTotalDegree.BCSHalting.CenterWeakMask
import Mathlib.Tactic

/-! Realize the manuscript's weak-mean set in the actual internal center,
including its boundary. Masking the mean by this event costs at most
0.81 times its mass in squared tracial L² norm. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterWeakMask

open Filter Topology UniformSpace Matrix CenterSignRounding CenterCoefficientBall CenterWeakMask
open TracialMatrixQuotient TracialBoundedClosure TracialQuotientAction
open TracialHilbertAction TracialDenseBounds TracialSignIndicators
open TracialCenterInvariantL2 TracialCenterMeanCoefficients TracialCenterCodeSeparation
open TracialCenterSpectralCovariance TracialCenterSoftEnergy TracialCenterSoftLimit
open TracialCenterCanonicalSign TracialCenterSignRounding
open scoped BigOperators Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def positiveEvent (x : E dim Ω) : E dim Ω := (1 / 2 : ℂ) • (1 + x)

theorem positive_isEvent (x : E dim Ω) (hx : star x = x) (hx2 : x * x = 1) :
    IsEvent dim Ω (positiveEvent dim Ω x) := by
  change IsEvent dim Ω ((1 / 2 : ℂ) • (1 + x))
  rw [← sub_neg_eq_add]
  exact negative_isEvent dim Ω (-x) (by rw [star_neg, hx]) (by rw [neg_mul_neg, hx2])

def weakEvent (hΩ : (Ω : Filter ℕ) ≤ atTop) (f : ∀ i, J i → ℝ) : E dim Ω :=
  positiveEvent dim Ω (signElement dim Ω Z (canonicalSign dim Ω Z hΩ
    (fun i j => weakTransform (f i j))))

theorem weak_isEvent (hΩ : (Ω : Filter ℕ) ≤ atTop) (f : ∀ i, J i → ℝ) :
    IsEvent dim Ω (weakEvent dim Ω Z hΩ f) :=
  positive_isEvent dim Ω _ (signElement_star dim Ω Z _) (signElement_self dim Ω Z _)

theorem dense_affine (X : BSeq dim) :
    dense dim Ω ((1 / 2 : ℂ) • (1 + X)) =
      (1 / 2 : ℂ) • (coeL2 dim Ω 1 + dense dim Ω X) := by
  change denseLinear dim Ω ((1 / 2 : ℂ) • (1 + X)) = _
  rw [map_smul, map_add]
  rfl

theorem dense_mul_right_contracts (X Y F : BSeq dim) (hF : BoundBy dim 1 F) :
    ‖dense dim Ω (X * F) - dense dim Ω (Y * F)‖ ≤ ‖dense dim Ω X - dense dim Ω Y‖ := by
  apply le_of_tendsto_of_tendsto (dense_dist_limit dim Ω _ _) (dense_dist_limit dim Ω _ _)
  apply Eventually.of_forall
  intro i
  change norm₂ dim i (X.val i * F.val i - Y.val i * F.val i) ≤ norm₂ dim i (X.val i - Y.val i)
  rw [← sub_mul]
  simpa only [one_mul] using (norm₂_mul_bounds dim i _ _ (hF i (X.val i - Y.val i))).2

set_option maxHeartbeats 1000000 in
-- Keep all products in the original bounded tracial quotient.
theorem weak_mask_norm_cap (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) :
    ‖coeL2 dim Ω (weakEvent dim Ω Z hΩ f * q dim Ω (ofCoefficients dim Z f hf))‖ ^ 2 ≤
      (81 / 100 : ℝ) * mass dim Ω (weakEvent dim Ω Z hΩ f) := by
  let g : ∀ i, J i → ℝ := fun i j => weakTransform (f i j)
  let a := canonicalSign dim Ω Z hΩ g
  let F := ofCoefficients dim Z f hf
  obtain ⟨Y, _, _, hY⟩ := sign_in_box dim Ω Z a
  let B := (1 / 2 : ℂ) • (1 + Y)
  let W (n : ℕ) := (1 / 2 : ℂ) • (1 + softSeq dim Z g ((n : ℝ) + 1))
  have hB : q dim Ω B = weakEvent dim Ω Z hΩ f := by
    apply Completion.coe_injective (E dim Ω)
    change dense dim Ω ((1 / 2 : ℂ) • (1 + Y)) =
      coeL2 dim Ω ((1 / 2 : ℂ) • (1 + signElement dim Ω Z a))
    rw [dense_affine, hY, TracialConditionalExpectation.coeL2_smul,
      TracialConditionalExpectation.coeL2_add]
    rfl
  have hW (n : ℕ) (i : ℕ) : (W n).val i =
      form (Z i) (fun j => softMask ((n : ℝ) + 1) (f i j)) := by
    change (1 / 2 : ℂ) • (1 + form (Z i) (fun j => CenterSoftSign.soft ((n : ℝ) + 1) (g i j))) = _
    have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hHalf, ← form_one (Z i), ← form_add, ← form_smul]
    congr 1
    funext j
    unfold softMask g
    ring
  have hT : Tendsto (fun n : ℕ => dense dim Ω (W n)) atTop (𝓝 (dense dim Ω B)) := by
    have h := (canonical_tendsto dim Ω Z hΩ g).comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun n : ℕ => dense dim Ω (softSeq dim Z g ((n : ℝ) + 1))) atTop
        (𝓝 (signVector dim Ω Z a)) := by
      apply h.congr
      intro n
      rw [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    have h'' := (tendsto_const_nhds (x := coeL2 dim Ω (1 : E dim Ω))).add h'
    have h''' := (tendsto_const_nhds (x := (1 / 2 : ℂ))).smul h''
    rw [show dense dim Ω B = (1 / 2 : ℂ) • (coeL2 dim Ω 1 + signVector dim Ω Z a) by
      unfold B; rw [dense_affine, hY]]
    refine h'''.congr (fun n => ?_)
    exact (dense_affine dim Ω _).symm
  have hProdT : Tendsto (fun n : ℕ => dense dim Ω (W n * F)) atTop (𝓝 (dense dim Ω (B * F))) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    apply (dense_mul_right_contracts dim Ω (W n) B F (coefficients_bound dim Z f hf)).trans_lt
    simpa only [dist_eq_norm] using hN n hn
  have hBound (n : ℕ) : ‖dense dim Ω (W n * F)‖ ^ 2 ≤
      (9 / 10 + 2 / ((n : ℝ) + 1)) ^ 2 * ‖dense dim Ω (W n)‖ ^ 2 := by
    apply le_of_tendsto_of_tendsto ((dense_norm_limit dim Ω (W n * F)).pow 2)
      (tendsto_const_nhds.mul ((dense_norm_limit dim Ω (W n)).pow 2))
    apply Eventually.of_forall
    intro i
    change norm₂ dim i ((W n).val i * form (Z i) (f i)) ^ 2 ≤
      (9 / 10 + 2 / ((n : ℝ) + 1)) ^ 2 * norm₂ dim i ((W n).val i) ^ 2
    rw [hW, norm₂_sq, norm₂_sq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (finite_masked_norm_sq (Z i) (by positivity) (f i)) (by positivity)
  have hZero : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim := le_of_tendsto_of_tendsto (hProdT.norm.pow 2)
    (((tendsto_const_nhds (x := (9 / 10 : ℝ))).add hZero).pow 2 |>.mul (hT.norm.pow 2))
    (Eventually.of_forall hBound)
  norm_num at hLim
  change ‖coeL2 dim Ω (q dim Ω (B * F))‖ ^ 2 ≤
    (81 / 100 : ℝ) * ‖coeL2 dim Ω (q dim Ω B)‖ ^ 2 at hLim
  rw [(q dim Ω).map_mul, hB, ← mass_eq_norm_sq dim Ω (weak_isEvent dim Ω Z hΩ f)] at hLim
  exact hLim

end Papers.LowTotalDegree.BCSHalting.TracialCenterWeakMask
