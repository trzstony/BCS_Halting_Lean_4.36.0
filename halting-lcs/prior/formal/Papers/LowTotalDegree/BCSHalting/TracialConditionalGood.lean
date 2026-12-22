module

public import Papers.LowTotalDegree.BCSHalting.TracialSpectralGoodCoefficients
public import Papers.LowTotalDegree.BCSHalting.TracialCenterPlaneMargin
import Mathlib.Tactic

/-! Exact conditional-correlation estimate on the complement of both
spectral exceptions. The additional mask is any nonnegative center
contraction, so it may be the parity-failure event and the good sets
for the other two predictions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialConditionalGood

open Filter Topology UniformSpace Matrix CenterSignRounding CenterConditionalGood CenterWeakMask
open CenterSoftSign TracialMatrixQuotient TracialCoordinateTrace TracialHilbertAction
open TracialDenseBounds TracialBoundedClosure TracialSignIndicators
open TracialCenterInvariantL2 TracialCenterMeanCoefficients
open TracialCenterSpectralCovariance TracialCenterSoftEnergy TracialCenterSoftLimit
open TracialCenterCanonicalSign TracialCenterWeakMask
open TracialCenterMarginEvent TracialCenterPlaneMargin
open TracialPositiveSpectralLimit TracialSpectralGoodCoefficients TracialBoundedProductLimit
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def goodEvent (hΩ : (Ω : Filter ℕ) ≤ atTop) (f g : ∀ i, J i → ℝ) : E dim Ω :=
  (1 - weakEvent dim Ω Z hΩ f) *
    (1 - marginEvent dim Ω Z hΩ (halfDifference f g) (1 / 20))

theorem trace_mass_tendsto (A : ℕ → BSeq dim) (B : BSeq dim)
    (h : Tendsto (fun n => dense dim Ω (A n)) atTop (𝓝 (dense dim Ω B))) :
    Tendsto (fun n => mass dim Ω (q dim Ω (A n))) atTop (𝓝 (mass dim Ω (q dim Ω B))) := by
  let F : L2 dim Ω → ℝ := fun x => (⟪coeL2 dim Ω 1, x⟫_ℂ).re
  have hF : Continuous F := Complex.continuous_re.comp (continuous_const.inner continuous_id)
  have hEq (X : BSeq dim) : F (dense dim Ω X) = mass dim Ω (q dim Ω X) := by
    change (⟪coeL2 dim Ω 1, coeL2 dim Ω (q dim Ω X)⟫_ℂ).re = _
    rw [inner_one]
    rfl
  rw [← hEq]
  exact (hF.continuousAt.tendsto.comp h).congr (fun n => hEq (A n))

set_option maxHeartbeats 1600000 in
-- Unfold the concrete tracial quotient only at the final trace comparison.
theorem mask_correlation (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (f g h : ∀ i, J i → ℝ) (hg : ∀ i j, |g i j| ≤ 1)
    (hh : ∀ i j, |h i j| ≤ 1) (hh₀ : ∀ i j, 0 ≤ h i j) :
    (8 / 10 : ℝ) * mass dim Ω (q dim Ω (ofCoefficients dim Z h hh) * goodEvent dim Ω Z hΩ f g) ≤
      mass dim Ω (q dim Ω (ofCoefficients dim Z h hh) * goodEvent dim Ω Z hΩ f g *
        q dim Ω (ofCoefficients dim Z g hg) *
        signElement dim Ω Z (canonicalSign dim Ω Z hΩ f)) := by
  let wf : ∀ i, J i → ℝ := fun i j => weakTransform (f i j)
  let mg : ∀ i, J i → ℝ := fun i j => |halfDifference f g i j| - 1 / 20
  let N := ofCoefficients dim Z g hg
  let T := ofCoefficients dim Z h hh
  obtain ⟨B, hB, hBB, hTB⟩ := exists_cut_lift_bounded dim Ω Z hΩ wf
  obtain ⟨C, hC, hCB, hTC⟩ := exists_cut_lift_bounded dim Ω Z hΩ mg
  let r := canonicalSign dim Ω Z hΩ f
  obtain ⟨R, hR, _, hRT⟩ := sign_in_box dim Ω Z r
  let X (n : ℕ) := 1 - positiveSeq dim Z wf (n + 2)
  let Y (n : ℕ) := 1 - positiveSeq dim Z mg (n + 2)
  let A (n : ℕ) := T * (X n * Y n)
  let G := T * ((1 - B) * (1 - C))
  let Rt (n : ℕ) := softSeq dim Z f ((n : ℝ) + 3)
  have hTR : Tendsto (fun n => dense dim Ω (Rt n)) atTop (𝓝 (dense dim Ω R)) := by
    rw [hRT]
    have hL := (canonical_tendsto dim Ω Z hΩ f).comp (tendsto_add_atTop_nat 3)
    apply hL.congr
    intro n
    rw [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
  have hTx : Tendsto (fun n => dense dim Ω (X n)) atTop (𝓝 (dense dim Ω (1 - B))) := by
    rw [dense_sub]
    refine (tendsto_const_nhds.sub (hTB.comp (tendsto_add_atTop_nat 2))).congr ?_
    intro n
    exact (dense_sub dim Ω _ _).symm
  have hTy : Tendsto (fun n => dense dim Ω (Y n)) atTop (𝓝 (dense dim Ω (1 - C))) := by
    rw [dense_sub]
    refine (tendsto_const_nhds.sub (hTC.comp (tendsto_add_atTop_nat 2))).congr ?_
    intro n
    exact (dense_sub dim Ω _ _).symm
  have hTA : Tendsto (fun n => dense dim Ω (A n)) atTop (𝓝 (dense dim Ω G)) := by
    have hXY := dense_mul_pair_tendsto dim Ω X Y (1 - B) (1 - C)
      (fun n => complement_seq_bound dim Z wf (n + 2)) hCB hTx hTy
    exact dense_mul_pair_tendsto dim Ω (fun _ => T) (fun n => X n * Y n) T ((1 - B) * (1 - C))
      (fun _ => coefficients_bound dim Z h hh) (product_bound dim _ _ hBB hCB)
      tendsto_const_nhds hXY
  have hAN (n : ℕ) : BoundBy dim 1 (A n * N) :=
    product_bound dim _ _ (product_bound dim _ _ (coefficients_bound dim Z h hh)
      (product_bound dim _ _ (complement_seq_bound dim Z wf (n + 2))
        (complement_seq_bound dim Z mg (n + 2)))) (coefficients_bound dim Z g hg)
  have hProd := dense_mul_pair_tendsto dim Ω (fun n => A n * N) Rt (G * N) R hAN hR
    (dense_mul_tendsto dim Ω A G N (coefficients_bound dim Z g hg) hTA) hTR
  have hLoc (n : ℕ) : (8 / 10 : ℝ) * mass dim Ω (q dim Ω (A n)) ≤
      mass dim Ω (q dim Ω (A n * N * Rt n)) := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (mass_limit dim Ω (A n)))
      (mass_limit dim Ω (A n * N * Rt n))
    apply Eventually.of_forall
    intro i
    let k : ℝ := (n : ℝ) + 3
    have hnk : ((n + 2 : ℕ) : ℝ) + 1 = k := by push_cast; unfold k; ring
    have hA : (A n).val i = form (Z i) (fun j => h i j * goodCoeff k (f i j) (g i j)) := by
      change form (Z i) (h i) *
        ((1 - positiveSeq dim Z wf (n + 2)).val i * (1 - positiveSeq dim Z mg (n + 2)).val i) = _
      rw [complement_seq_form, complement_seq_form, form_mul, form_mul, hnk]
      rfl
    change (8 / 10 : ℝ) * (τ dim i ((A n).val i)).re ≤
      (τ dim i ((A n).val i * form (Z i) (g i) *
        form (Z i) (fun j => soft k (f i j)))).re
    rw [hA, form_mul, form_mul, normalized_trace_form, normalized_trace_form, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hk : 3 ≤ k := by unfold k; linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hpt := good_lower hk (f i j) (g i j)
    have hpt' := mul_le_mul_of_nonneg_left hpt
      (mul_nonneg (weight_nonneg (Z i) j) (hh₀ i j))
    nlinarith only [hpt']
  have hLim := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (trace_mass_tendsto dim Ω A G hTA))
    (trace_mass_tendsto dim Ω (fun n => A n * N * Rt n) (G * N * R) hProd)
    (Eventually.of_forall hLoc)
  have hRclass : q dim Ω R = signElement dim Ω Z r := Completion.coe_injective (E dim Ω) hRT
  have hG : q dim Ω G = q dim Ω T * goodEvent dim Ω Z hΩ f g := by
    unfold G goodEvent
    rw [(q dim Ω).map_mul, (q dim Ω).map_mul, (q dim Ω).map_sub, (q dim Ω).map_sub,
      (q dim Ω).map_one, hB, hC]
    rfl
  have hPq : q dim Ω (G * N * R) = q dim Ω G * q dim Ω N * q dim Ω R := by
    simp only [(q dim Ω).map_mul]
  rw [hPq, hRclass, hG] at hLim
  exact hLim

end Papers.LowTotalDegree.BCSHalting.TracialConditionalGood
