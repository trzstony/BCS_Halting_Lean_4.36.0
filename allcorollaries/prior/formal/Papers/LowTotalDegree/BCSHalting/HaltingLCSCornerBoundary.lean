module

public import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
import Mathlib.Tactic

/-! Normalized right-corner error, with a common positive normalization.
The bounds keep the commutator at the actual corner, not a global norm. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary

open Matrix Unitary SlofstraSixRows BaseRestrictionGap
open scoped Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

def atCorner (e X : Matrix n n ℂ) (r : ℝ) : ℝ := ‖X * e‖ / r

def boundary (e : Matrix n n ℂ) (r : ℝ) (U₀ : U n) : ℝ :=
  ‖(U₀ : Matrix n n ℂ) * e - e * U₀‖ / r

theorem boundary_nonneg (e : Matrix n n ℂ) {r : ℝ} (hr : 0 ≤ r) (U₀ : U n) :
    0 ≤ boundary e r U₀ := div_nonneg (norm_nonneg _) hr

theorem boundary_mul (e : Matrix n n ℂ) {r : ℝ} (hr : 0 < r) (U₀ V₀ : U n) :
    boundary e r (U₀ * V₀) ≤ boundary e r U₀ + boundary e r V₀ := by
  let A : Matrix n n ℂ := U₀
  let B : Matrix n n ℂ := V₀
  have he : A * B * e - e * (A * B) = A * (B * e - e * B) + (A * e - e * A) * B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
    abel
  unfold boundary
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right hr).mpr
  change ‖A * B * e - e * (A * B)‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖A * (B * e - e * B)‖ + ‖(A * e - e * A) * B‖ := norm_add_le _ _
    _ = _ := by
      change ‖(U₀ : Matrix n n ℂ) * (B * e - e * B)‖ +
        ‖(A * e - e * A) * (V₀ : Matrix n n ℂ)‖ = _
      rw [frobenius_unitary_mul, frobenius_mul_unitary, add_comm]

theorem boundary_inv (e : Matrix n n ℂ) (r : ℝ) (U₀ : U n) :
    boundary e r U₀⁻¹ = boundary e r U₀ := by
  let A : Matrix n n ℂ := U₀
  let B : Matrix n n ℂ := ((U₀⁻¹ : U n) : Matrix n n ℂ)
  have hBA : B * A = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg Subtype.val (inv_mul_cancel U₀)
  have hAB : A * B = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg Subtype.val (mul_inv_cancel U₀)
  have he : B * e - e * B = -(B * (A * e - e * A) * B) := by
    rw [Matrix.mul_sub, ← mul_assoc B A e, hBA, Matrix.one_mul, Matrix.sub_mul,
      ← mul_assoc B e A, mul_assoc (B * e) A B, hAB, Matrix.mul_one, neg_sub]
  unfold boundary
  change ‖B * e - e * B‖ / r = ‖A * e - e * A‖ / r
  rw [he, norm_neg]
  change ‖((U₀⁻¹ : U n) : Matrix n n ℂ) * (A * e - e * A) *
    ((U₀⁻¹ : U n) : Matrix n n ℂ)‖ / r = _
  rw [frobenius_mul_unitary, frobenius_unitary_mul]

/-- Right multiplication by a unitary changes the corner norm by at most
its weighted commutator times a left multiplier bound. -/
theorem right_corner_change (e X : Matrix n n ℂ) {r : ℝ} (hr : 0 < r)
    (U₀ : U n) (M : ℝ) (hM : ∀ A : Matrix n n ℂ, ‖X * A‖ ≤ M * ‖A‖) :
    |atCorner e (X * U₀) r - atCorner e X r| ≤ M * boundary e r U₀ := by
  let U' : Matrix n n ℂ := U₀
  have he : X * U' * e - X * e * U' = X * (U' * e - e * U') := by
    simp only [Matrix.mul_sub, mul_assoc]
  have hb := abs_norm_sub_norm_le (X * U' * e) (X * e * U')
  rw [he] at hb
  have hs : ‖X * e * U'‖ = ‖X * e‖ := frobenius_mul_unitary U₀ (X * e)
  rw [hs] at hb
  unfold atCorner boundary
  rw [← sub_div, abs_div, abs_of_pos hr, ← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hr).mpr (hb.trans (hM _))

theorem diff_unitaries_left (U₀ V₀ : U n) (A : Matrix n n ℂ) :
    ‖((U₀ : Matrix n n ℂ) - V₀) * A‖ ≤ 2 * ‖A‖ := by
  rw [Matrix.sub_mul]
  calc
    _ ≤ ‖(U₀ : Matrix n n ℂ) * A‖ + ‖(V₀ : Matrix n n ℂ) * A‖ := norm_sub_le _ _
    _ = _ := by rw [frobenius_unitary_mul, frobenius_unitary_mul, two_mul]

theorem atCorner_left_unitary (e X : Matrix n n ℂ) (r : ℝ) (U₀ : U n) :
    atCorner e ((U₀ : Matrix n n ℂ) * X) r = atCorner e X r := by
  simp only [atCorner, mul_assoc, frobenius_unitary_mul]

/-- For exact multiplicative substitutions at a pair of arguments, the
normalized increment differs from the input discrepancy by at most the
two relevant right-corner commutators. -/
theorem exact_increment_change (e : Matrix n n ℂ) {r : ℝ} (hr : 0 < r)
    (Sg Sa Tg Ta : U n) :
    |atCorner e
        (((Sg * Sa * (Tg * Ta)⁻¹ : U n) : Matrix n n ℂ) -
          ((Sg * Tg⁻¹ : U n) : Matrix n n ℂ)) r -
      atCorner e ((Sa : Matrix n n ℂ) - Ta) r| ≤
        2 * (boundary e r Tg + boundary e r Ta) := by
  let D₀ : Matrix n n ℂ := ((Sa * Ta⁻¹ : U n) : Matrix n n ℂ) - 1
  let D₁ : Matrix n n ℂ := (Sa : Matrix n n ℂ) - Ta
  have hinc : (((Sg * Sa * (Tg * Ta)⁻¹ : U n) : Matrix n n ℂ) -
      ((Sg * Tg⁻¹ : U n) : Matrix n n ℂ)) =
        (Sg : Matrix n n ℂ) * (D₀ * ((Tg⁻¹ : U n) : Matrix n n ℂ)) := by
    simp only [D₀, _root_.mul_inv_rev, Submonoid.coe_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, mul_assoc]
  have hmid : D₀ = D₁ * ((Ta⁻¹ : U n) : Matrix n n ℂ) := by
    have hTa : (Ta : Matrix n n ℂ) * ((Ta⁻¹ : U n) : Matrix n n ℂ) = 1 := by
      change ((Ta * Ta⁻¹ : U n) : Matrix n n ℂ) = 1
      rw [mul_inv_cancel, OneMemClass.coe_one]
    simp only [D₀, D₁, Matrix.sub_mul, Submonoid.coe_mul, hTa]
  have hA := right_corner_change e D₀ hr Tg⁻¹ 2
    (fun X => diff_unitaries_left (Sa * Ta⁻¹) 1 X)
  have hB := right_corner_change e D₁ hr Ta⁻¹ 2 (diff_unitaries_left Sa Ta)
  rw [← hmid, boundary_inv] at hB
  rw [boundary_inv] at hA
  rw [hinc, atCorner_left_unitary]
  exact (abs_sub_le _ (atCorner e D₀ r) _).trans
    (by linarith only [add_le_add hA hB])

theorem atCorner_add_le (e X Y : Matrix n n ℂ) {r : ℝ} (hr : 0 < r) :
    atCorner e (X + Y) r ≤ atCorner e X r + atCorner e Y r := by
  unfold atCorner
  rw [Matrix.add_mul, ← add_div]
  exact (div_le_div_iff_of_pos_right hr).mpr (norm_add_le _ _)

theorem atCorner_neg (e X : Matrix n n ℂ) (r : ℝ) :
    atCorner e (-X) r = atCorner e X r := by simp [atCorner]

theorem atCorner_abs_sub (e X Y : Matrix n n ℂ) {r : ℝ} (hr : 0 < r) :
    |atCorner e X r - atCorner e Y r| ≤ atCorner e (X - Y) r := by
  unfold atCorner
  rw [← sub_div, abs_div, abs_of_pos hr, Matrix.sub_mul]
  exact (div_le_div_iff_of_pos_right hr).mpr (abs_norm_sub_norm_le _ _)

private theorem unit_mul_inv_coe (S : U n) :
    (S : Matrix n n ℂ) * ((S⁻¹ : U n) : Matrix n n ℂ) = 1 := by
  change ((S * S⁻¹ : U n) : Matrix n n ℂ) = 1
  rw [mul_inv_cancel, OneMemClass.coe_one]

private theorem unit_inv_mul_coe (S : U n) :
    ((S⁻¹ : U n) : Matrix n n ℂ) * (S : Matrix n n ℂ) = 1 := by
  change ((S⁻¹ * S : U n) : Matrix n n ℂ) = 1
  rw [inv_mul_cancel, OneMemClass.coe_one]

/-- Inverting differences costs only the boundary of the rightmost
factor in the inverse-difference identity. -/
theorem inverse_corner_le (e : Matrix n n ℂ) {r : ℝ} (hr : 0 < r) (S T : U n) :
    atCorner e (((S⁻¹ : U n) : Matrix n n ℂ) - ((T⁻¹ : U n) : Matrix n n ℂ)) r ≤
      atCorner e ((S : Matrix n n ℂ) - T) r + 2 * boundary e r T := by
  have he :
      (((S⁻¹ : U n) : Matrix n n ℂ) - ((T⁻¹ : U n) : Matrix n n ℂ)) =
        ((S⁻¹ : U n) : Matrix n n ℂ) *
          (((T : Matrix n n ℂ) - S) * ((T⁻¹ : U n) : Matrix n n ℂ)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, unit_mul_inv_coe, Matrix.mul_one]
    rw [← mul_assoc, unit_inv_mul_coe, Matrix.one_mul]
  rw [he, atCorner_left_unitary]
  have hb := right_corner_change e ((T : Matrix n n ℂ) - S) hr T⁻¹ 2
    (diff_unitaries_left T S)
  rw [boundary_inv] at hb
  have h := (le_abs_self _).trans hb
  have hneg : atCorner e ((T : Matrix n n ℂ) - S) r =
      atCorner e ((S : Matrix n n ℂ) - T) r := by
    rw [show (T : Matrix n n ℂ) - S = -((S : Matrix n n ℂ) - T) by abel, atCorner_neg]
  rw [hneg] at h
  linarith only [h]

/-- Compare two products with right inverse factors, allowing approximate
multiplicativity on the corner instead of in global Frobenius norm. -/
theorem product_inverse_corner_le (e : Matrix n n ℂ) {r : ℝ} (hr : 0 < r)
    (S P T Q : U n) :
    atCorner e (((S * T⁻¹ : U n) : Matrix n n ℂ) - ((P * Q⁻¹ : U n) : Matrix n n ℂ)) r ≤
      atCorner e ((S : Matrix n n ℂ) - P) r + atCorner e ((T : Matrix n n ℂ) - Q) r +
        2 * (boundary e r T + boundary e r Q) := by
  have he :
      (((S * T⁻¹ : U n) : Matrix n n ℂ) - ((P * Q⁻¹ : U n) : Matrix n n ℂ)) =
        ((S : Matrix n n ℂ) - P) * ((T⁻¹ : U n) : Matrix n n ℂ) +
        (P : Matrix n n ℂ) * (((T⁻¹ : U n) : Matrix n n ℂ) - ((Q⁻¹ : U n) : Matrix n n ℂ)) := by
    simp only [Submonoid.coe_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  apply (atCorner_add_le _ _ _ hr).trans
  rw [atCorner_left_unitary]
  have h := right_corner_change e ((S : Matrix n n ℂ) - P) hr T⁻¹ 2
    (diff_unitaries_left S P)
  rw [boundary_inv] at h
  have ha := (le_abs_self _).trans h
  have hb := inverse_corner_le e hr T Q
  linarith only [ha, hb]

/-- Approximate shift comparison. The right side uses only the two
local multiplicativity errors and three boundary terms for T. -/
theorem approximate_increment_change (e : Matrix n n ℂ) {r : ℝ} (hr : 0 < r)
    (Sga Sg Sa Tga Tg Ta : U n) :
    |atCorner e (((Sga * Tga⁻¹ : U n) : Matrix n n ℂ) -
          ((Sg * Tg⁻¹ : U n) : Matrix n n ℂ)) r -
      atCorner e ((Sa : Matrix n n ℂ) - Ta) r| ≤
        atCorner e ((Sga : Matrix n n ℂ) - ((Sg * Sa : U n) : Matrix n n ℂ)) r +
        atCorner e ((Tga : Matrix n n ℂ) - ((Tg * Ta : U n) : Matrix n n ℂ)) r +
        2 * boundary e r Tga + 4 * (boundary e r Tg + boundary e r Ta) := by
  let A : Matrix n n ℂ := ((Sga * Tga⁻¹ : U n) : Matrix n n ℂ) -
    ((Sg * Tg⁻¹ : U n) : Matrix n n ℂ)
  let B : Matrix n n ℂ := ((Sg * Sa * (Tg * Ta)⁻¹ : U n) : Matrix n n ℂ) -
    ((Sg * Tg⁻¹ : U n) : Matrix n n ℂ)
  have hA := atCorner_abs_sub e A B hr
  have he : A - B = ((Sga * Tga⁻¹ : U n) : Matrix n n ℂ) -
      ((Sg * Sa * (Tg * Ta)⁻¹ : U n) : Matrix n n ℂ) := by
    unfold A B
    abel
  rw [he] at hA
  have hb := hA.trans (product_inverse_corner_le e hr Sga (Sg * Sa) Tga (Tg * Ta))
  have hc := exact_increment_change e hr Sg Sa Tg Ta
  have hd := boundary_mul e hr Tg Ta
  change |atCorner e A r - atCorner e ((Sa : Matrix n n ℂ) - Ta) r| ≤ _
  apply (abs_sub_le _ (atCorner e B r) _).trans
  linarith only [add_le_add hb hc, hd]

/-- Moving the right factor of a commutator back into conjugation has
only its one normalized boundary cost. -/
theorem commutator_conj_change (e : Matrix n n ℂ) {r : ℝ} (hr : 0 < r)
    (X Y : U n) :
    |atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Y * X : U n) : Matrix n n ℂ)) r -
      atCorner e (((X * Y * X⁻¹ : U n) : Matrix n n ℂ) - Y) r| ≤
        2 * boundary e r X := by
  have hs : (((X * Y * X⁻¹ : U n) : Matrix n n ℂ) - Y) * (X : Matrix n n ℂ) =
      (((X * Y : U n) : Matrix n n ℂ) - ((Y * X : U n) : Matrix n n ℂ)) := by
    simp only [Submonoid.coe_mul, Matrix.sub_mul, mul_assoc, unit_inv_mul_coe,
      Matrix.mul_one]
  have h := right_corner_change e
    (((X * Y * X⁻¹ : U n) : Matrix n n ℂ) - Y) hr X 2
    (diff_unitaries_left _ Y)
  rwa [hs] at h

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary
