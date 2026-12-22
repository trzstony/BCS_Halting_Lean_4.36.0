module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterSpectralCovariance
public import Papers.LowTotalDegree.BCSHalting.CenterSoftSign
public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignRounding
import Mathlib.Tactic

/-! Squared distance between softer and sharper signs is paid by their
decrease in trace. Their squared involution defect is paid by the same
decrease at twice the cutoff slope. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterSoftEnergy

open Filter Topology Matrix CenterSignRounding CenterSoftSign
open TracialMatrixQuotient TracialLimitFunctional TracialCoordinateTrace
open TracialHilbertAction TracialSignIndicators TracialDenseBounds
open TracialCenterSpectralCovariance TracialCenterSignRounding
open scoped BigOperators Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def softSeq (f : ∀ i, J i → ℝ) (k : ℝ) : BSeq dim :=
  ofCoefficients dim Z (fun i j => soft k (f i j)) (fun i j => soft_abs k (f i j))

theorem normalized_trace_form (i : ℕ) (f : J i → ℝ) :
    (τ dim i (form (Z i) f)).re = (∑ j, weight (Z i) j * f j) / dim i := by
  rw [τ, ← Complex.ofReal_natCast, Complex.div_ofReal_re, trace_form]

theorem coordinate_energy_bound (i : ℕ) (a b e : J i → ℝ)
    (h : ∀ j, e j ^ 2 ≤ 2 * (a j - b j)) :
    norm₂ dim i (form (Z i) e) ^ 2 ≤
      2 * ((τ dim i (form (Z i) a)).re - (τ dim i (form (Z i) b)).re) := by
  rw [norm₂_sq, norm_sq_form, normalized_trace_form, normalized_trace_form, ← sub_div,
    ← mul_div_assoc, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  have hj := mul_le_mul_of_nonneg_left (h j) (weight_nonneg (Z i) j)
  nlinarith only [hj]

theorem soft_seq_energy_coord (f : ∀ i, J i → ℝ) (i : ℕ) {k l : ℝ}
    (hk : 0 ≤ k) (hkl : k ≤ l) :
    norm₂ dim i ((softSeq dim Z f k).val i - (softSeq dim Z f l).val i) ^ 2 ≤
      2 * ((τ dim i ((softSeq dim Z f k).val i)).re -
        (τ dim i ((softSeq dim Z f l).val i)).re) := by
  change norm₂ dim i (form (Z i) _ - form (Z i) _) ^ 2 ≤ _
  rw [form_sub]
  exact coordinate_energy_bound dim Z i _ _ _ (fun j => soft_gap_sq hk hkl (f i j))

theorem soft_seq_defect_coord (f : ∀ i, J i → ℝ) (i : ℕ) {k : ℝ}
    (hk : 0 ≤ k) :
    norm₂ dim i (((softSeq dim Z f k) * (softSeq dim Z f k)).val i - 1) ^ 2 ≤
      2 * ((τ dim i ((softSeq dim Z f k).val i)).re -
        (τ dim i ((softSeq dim Z f (2 * k)).val i)).re) := by
  change norm₂ dim i (form (Z i) _ * form (Z i) _ - 1) ^ 2 ≤ _
  rw [form_mul, ← form_one (Z i), form_sub]
  apply coordinate_energy_bound dim Z i
  intro j
  let s := soft k (f i j)
  have h₀ : 0 ≤ 1 - s ^ 2 := soft_defect_nonneg k (f i j)
  have h₁ : 1 - s ^ 2 ≤ 1 := by linarith only [sq_nonneg s]
  have h := mul_le_mul_of_nonneg_left h₁ h₀
  have h₂ := soft_defect_le_double hk (f i j)
  change (s * s - 1) ^ 2 ≤ 2 * (s - soft (2 * k) (f i j))
  calc
    _ = (1 - s ^ 2) * (1 - s ^ 2) := by ring
    _ ≤ 1 - s ^ 2 := by simpa only [mul_one] using h
    _ ≤ _ := h₂

theorem mass_limit (X : BSeq dim) :
    Tendsto (fun i => (τ dim i (X.val i)).re) Ω (𝓝 (mass dim Ω (q dim Ω X))) :=
  Complex.continuous_re.continuousAt.tendsto.comp (tendsto_seqTrace dim Ω X)

theorem lift_coordinate_energy (X Y U V : BSeq dim)
    (h : ∀ i, norm₂ dim i (X.val i - Y.val i) ^ 2 ≤
      2 * ((τ dim i (U.val i)).re - (τ dim i (V.val i)).re)) :
    ‖dense dim Ω X - dense dim Ω Y‖ ^ 2 ≤
      2 * (mass dim Ω (q dim Ω U) - mass dim Ω (q dim Ω V)) := by
  exact le_of_tendsto_of_tendsto ((dense_dist_limit dim Ω X Y).pow 2)
    (tendsto_const_nhds.mul ((mass_limit dim Ω U).sub (mass_limit dim Ω V)))
    (Eventually.of_forall h)

theorem soft_energy (f : ∀ i, J i → ℝ) {k l : ℝ} (hk : 0 ≤ k) (hkl : k ≤ l) :
    ‖dense dim Ω (softSeq dim Z f k) - dense dim Ω (softSeq dim Z f l)‖ ^ 2 ≤
      2 * (mass dim Ω (q dim Ω (softSeq dim Z f k)) -
        mass dim Ω (q dim Ω (softSeq dim Z f l))) :=
  lift_coordinate_energy dim Ω _ _ _ _ (fun i => soft_seq_energy_coord dim Z f i hk hkl)

theorem soft_defect (f : ∀ i, J i → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ‖dense dim Ω (softSeq dim Z f k * softSeq dim Z f k) - dense dim Ω 1‖ ^ 2 ≤
      2 * (mass dim Ω (q dim Ω (softSeq dim Z f k)) -
        mass dim Ω (q dim Ω (softSeq dim Z f (2 * k)))) :=
  lift_coordinate_energy dim Ω _ _ _ _ (fun i => soft_seq_defect_coord dim Z f i hk)

end Papers.LowTotalDegree.BCSHalting.TracialCenterSoftEnergy
