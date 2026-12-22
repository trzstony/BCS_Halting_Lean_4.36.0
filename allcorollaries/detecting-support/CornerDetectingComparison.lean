import BinaryFourierTransport
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary
import Papers.LowTotalDegree.BCSHalting.BaseCutIsometry

/-! The normalized-corner comparison of two approximately multiplicative
maps, with an explicit uniform error budget instead of an o(1) term. -/

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.DetectingSupport

open Matrix
open Papers.LowTotalDegree.Dilation
open Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
open Papers.LowTotalDegree.BCSHalting.BaseCutIsometry
open Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary

noncomputable section

variable {n : Type} {V Ω : Type*} [Fintype n] [DecidableEq n]
  [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] [Fintype Ω] [Nonempty Ω]

set_option maxHeartbeats 1000000 in
private theorem norm_hs (M : Matrix n n ℂ) : ‖hs M‖ = ‖M‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (hs_sq_eq_frob_sq M)

theorem corner_diff_le_two (e : Matrix n n ℂ) (he : e ≠ 0) (u v : U n) :
    atCorner e ((u : Matrix n n ℂ) - v) ‖e‖ ≤ 2 := by
  unfold atCorner
  exact (div_le_iff₀ (norm_pos_iff.mpr he)).mpr (diff_unitaries_left u v e)

set_option maxHeartbeats 1500000 in
/-- Explicit form of eq:uniform-comparison. For a projection, the
normalization ‖e‖_F is exactly the unnormalized rank square root, so it
equals the paper's normalized ratio. Only the right-side map's boundary
is needed by this directional estimate. -/
theorem corner_uniformity {d : ℕ} (basis : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hdet : Detecting p s)
    (e : Matrix n n ℂ) (he : e ≠ 0) (S T : V → U n) (α β : ℝ)
    (hB : ∀ a, boundary e ‖e‖ (T a) ≤ α)
    (hS : ∀ x a, atCorner e ((S (x + a) : Matrix n n ℂ) -
      ((S x * S a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (hT : ∀ x a, atCorner e ((T (x + a) : Matrix n n ℂ) -
      ((T x * T a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (a : V) :
    atCorner e ((S a : Matrix n n ℂ) - T a) ‖e‖ ^ 2 ≤
      p⁻¹ * (𝔼 z : Ω, atCorner e ((S (s z) : Matrix n n ℂ) - T (s z)) ‖e‖ ^ 2) +
        (1 + p⁻¹) * (4 * (2 * β + 10 * α)) := by
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (n × n)) :=
    InnerProductSpace.rclikeToReal ℂ _
  let f (x : V) := (‖e‖⁻¹ : ℝ) •
    hs (((S x * (T x)⁻¹ : U n) : Matrix n n ℂ) * e)
  let D (a : V) := atCorner e ((S a : Matrix n n ℂ) - T a) ‖e‖
  refine approximate_shift_uniformity basis s p hp hdet f (fun a => D a ^ 2)
    (4 * (2 * β + 10 * α)) ?_ a
  intro a x
  have hI (x a) : ‖f (x + a) - f x‖ = atCorner e
      (((S (x+a) * (T (x+a))⁻¹ : U n) : Matrix n n ℂ) -
        ((S x * (T x)⁻¹ : U n) : Matrix n n ℂ)) ‖e‖ := by
    simp only [f, ← smul_sub, ← hs_sub, ← Matrix.sub_mul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg e)),
      norm_hs, atCorner, div_eq_mul_inv, mul_comm]
  have hi := approximate_increment_change e (norm_pos_iff.mpr he)
    (S (x + a)) (S x) (S a) (T (x + a)) (T x) (T a)
  rw [← hI] at hi
  have hdiff : |‖f (x + a) - f x‖ - D a| ≤ 2 * β + 10 * α := by
    exact hi.trans (by linarith only [hS x a, hT x a, hB (x + a), hB x, hB a])
  have hu : ‖f (x + a) - f x‖ ≤ 2 := by
    rw [hI]
    exact corner_diff_le_two e he _ _
  have hv : D a ≤ 2 := corner_diff_le_two e he _ _
  have hpos : 0 ≤ ‖f (x + a) - f x‖ + D a := by unfold D atCorner; positivity
  rw [show ‖f (x + a) - f x‖ ^ 2 - D a ^ 2 =
    (‖f (x + a) - f x‖ - D a) * (‖f (x + a) - f x‖ + D a) by ring,
    abs_mul, abs_of_nonneg hpos, mul_comm 4]
  exact mul_le_mul hdiff (by linarith only [hu, hv]) hpos
    ((abs_nonneg _).trans hdiff)

private theorem comm_sq_change (e : Matrix n n ℂ) (he : e ≠ 0) (X Y : U n) :
    |atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Y * X : U n) : Matrix n n ℂ)) ‖e‖ ^ 2 -
      atCorner e (((X * Y * X⁻¹ : U n) : Matrix n n ℂ) - Y) ‖e‖ ^ 2| ≤
        8 * boundary e ‖e‖ X := by
  let a := atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Y * X : U n) : Matrix n n ℂ)) ‖e‖
  let b := atCorner e (((X * Y * X⁻¹ : U n) : Matrix n n ℂ) - Y) ‖e‖
  change |a ^ 2 - b ^ 2| ≤ _
  have hd : |a - b| ≤ 2 * boundary e ‖e‖ X :=
    commutator_conj_change e (norm_pos_iff.mpr he) X Y
  have ha : a ≤ 2 := corner_diff_le_two e he _ _
  have hb : b ≤ 2 := corner_diff_le_two e he _ _
  have hpos : 0 ≤ a + b := by dsimp [a, b, atCorner]; positivity
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg hpos]
  calc
    _ ≤ (2 * boundary e ‖e‖ X) * 4 :=
      mul_le_mul hd (by linarith only [ha, hb]) hpos ((abs_nonneg _).trans hd)
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- Uniform commutator loss in one variable from the detecting support.
The fixed factor needs only a corner-boundary estimate. -/
theorem commutation_one_variable {d : ℕ} (basis : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hdet : Detecting p s)
    (e : Matrix n n ℂ) (he : e ≠ 0) (X : U n) (Y : V → U n) (α β : ℝ)
    (hX : boundary e ‖e‖ X ≤ α) (hY : ∀ a, boundary e ‖e‖ (Y a) ≤ α)
    (hYm : ∀ x a, atCorner e ((Y (x + a) : Matrix n n ℂ) -
      ((Y x * Y a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (hCm : ∀ x a, atCorner e (((X * Y (x + a) * X⁻¹ : U n) : Matrix n n ℂ) -
      (((X * Y x * X⁻¹) * (X * Y a * X⁻¹) : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (a : V) :
    atCorner e (((X * Y a : U n) : Matrix n n ℂ) - ((Y a * X : U n) : Matrix n n ℂ)) ‖e‖ ^ 2 ≤
      p⁻¹ * (𝔼 z : Ω, atCorner e (((X * Y (s z) : U n) : Matrix n n ℂ) -
        ((Y (s z) * X : U n) : Matrix n n ℂ)) ‖e‖ ^ 2) +
      (1 + p⁻¹) * (8 * β + 48 * α) := by
  let D (a : V) := atCorner e (((X * Y a : U n) : Matrix n n ℂ) -
    ((Y a * X : U n) : Matrix n n ℂ)) ‖e‖ ^ 2
  let C (a : V) := atCorner e (((X * Y a * X⁻¹ : U n) : Matrix n n ℂ) - Y a) ‖e‖ ^ 2
  have h (a : V) : |D a - C a| ≤ 8 * α :=
    (comm_sq_change e he X (Y a)).trans (mul_le_mul_of_nonneg_left hX (by norm_num))
  have hav : (𝔼 z : Ω, C (s z)) ≤ (𝔼 z : Ω, D (s z)) + 8 * α := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset Ω)) (a := 8 * α) Finset.univ_nonempty, ← Finset.expect_add_distrib]
    simp only [Finset.expect, NNRat.smul_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => by
      linarith only [(abs_le.mp (h (s z))).1]) (by positivity)
  have hu : C a ≤ p⁻¹ * (𝔼 z : Ω, C (s z)) + (1 + p⁻¹) * (4 * (2 * β + 10 * α)) :=
    corner_uniformity basis s p hp hdet e he (fun z => X * Y z * X⁻¹) Y α β hY hCm hYm a
  change D a ≤ _
  nlinarith only [(abs_le.mp (h a)).2, hu, mul_le_mul_of_nonneg_left hav (inv_nonneg.mpr hp.le)]

/-- Conjugating the additive map costs only the boundary of the fixed unitary. -/
theorem conjugated_additivity (e : Matrix n n ℂ) (he : e ≠ 0) (X u v w : U n) :
    atCorner e (((X * u * X⁻¹ : U n) : Matrix n n ℂ) -
      (((X * v * X⁻¹) * (X * w * X⁻¹) : U n) : Matrix n n ℂ)) ‖e‖ ≤
      atCorner e ((u : Matrix n n ℂ) - ((v * w : U n) : Matrix n n ℂ)) ‖e‖ +
        2 * boundary e ‖e‖ X := by
  let D : Matrix n n ℂ := (u : Matrix n n ℂ) - ((v * w : U n) : Matrix n n ℂ)
  have hg : (X * v * X⁻¹) * (X * w * X⁻¹) = X * (v * w) * X⁻¹ := by group
  rw [hg]
  have hh : (((X * u * X⁻¹ : U n) : Matrix n n ℂ) -
      ((X * (v * w) * X⁻¹ : U n) : Matrix n n ℂ)) =
      (X : Matrix n n ℂ) * (D * ((X⁻¹ : U n) : Matrix n n ℂ)) := by
    simp only [D, Submonoid.coe_mul, Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
  rw [hh, atCorner_left_unitary]
  have hi := right_corner_change e D (norm_pos_iff.mpr he) X⁻¹ 2
    (diff_unitaries_left u (v * w))
  rw [boundary_inv] at hi
  linarith only [(abs_le.mp hi).2]

private theorem cut_comm_symm (e : Matrix n n ℂ) (X Y : U n) :
    atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Y * X : U n) : Matrix n n ℂ)) ‖e‖ ^ 2 =
      atCorner e (((Y * X : U n) : Matrix n n ℂ) - ((X * Y : U n) : Matrix n n ℂ)) ‖e‖ ^ 2 := by
  rw [← atCorner_neg e (((X * Y : U n) : Matrix n n ℂ) -
    ((Y * X : U n) : Matrix n n ℂ)), neg_sub]

set_option maxHeartbeats 1500000 in
/-- Two applications of the same contractive Fourier comparison promote the
actual independent detecting-support mean to a uniform squared defect. -/
theorem commutation_two_variables {d : ℕ} (basis : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hdet : Detecting p s)
    (e : Matrix n n ℂ) (he : e ≠ 0) (X Y : V → U n) (α β : ℝ)
    (hX : ∀ a, boundary e ‖e‖ (X a) ≤ α)
    (hY : ∀ a, boundary e ‖e‖ (Y a) ≤ α)
    (hXm : ∀ x a, atCorner e ((X (x + a) : Matrix n n ℂ) -
      ((X x * X a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (hYm : ∀ x a, atCorner e ((Y (x + a) : Matrix n n ℂ) -
      ((Y x * Y a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (a b : V) :
    atCorner e (((X a * Y b : U n) : Matrix n n ℂ) - ((Y b * X a : U n) : Matrix n n ℂ))
      ‖e‖ ^ 2 ≤
      p⁻¹ ^ 2 * (𝔼 z : Ω, 𝔼 w : Ω, atCorner e
        (((X (s z) * Y (s w) : U n) : Matrix n n ℂ) -
          ((Y (s w) * X (s z) : U n) : Matrix n n ℂ)) ‖e‖ ^ 2) +
        (1 + p⁻¹) ^ 2 * (8 * β + 64 * α) := by
  let D (a b : V) := atCorner e (((X a * Y b : U n) : Matrix n n ℂ) -
    ((Y b * X a : U n) : Matrix n n ℂ)) ‖e‖ ^ 2
  let E := (1 + p⁻¹) * (8 * (β + 2 * α) + 48 * α)
  have ha : 0 ≤ α := (boundary_nonneg e (norm_nonneg e) (X a)).trans (hX a)
  have hy (a b : V) : D a b ≤ p⁻¹ * (𝔼 w : Ω, D a (s w)) + E :=
    commutation_one_variable basis s p hp hdet e he (X a) Y α (β + 2 * α)
      (hX a) hY (fun x y => (hYm x y).trans (by linarith only [ha]))
      (fun x y => (conjugated_additivity e he (X a) (Y (x+y)) (Y x) (Y y)).trans
        (by linarith only [hYm x y, hX a])) b
  have hx (a b : V) : D a b ≤ p⁻¹ * (𝔼 z : Ω, D (s z) b) + E := by
    have h := commutation_one_variable basis s p hp hdet e he (Y b) X α (β + 2 * α)
      (hY b) hX (fun x y => (hXm x y).trans (by linarith only [ha]))
      (fun x y => (conjugated_additivity e he (Y b) (X (x+y)) (X x) (X y)).trans
        (by linarith only [hXm x y, hY b])) a
    simp_rw [cut_comm_symm e (Y b)] at h
    exact h
  have hmean : (𝔼 z : Ω, D (s z) b) ≤
      p⁻¹ * (𝔼 z : Ω, 𝔼 w : Ω, D (s z) (s w)) + E := by
    rw [Finset.mul_expect, ← Finset.expect_const (s := (Finset.univ : Finset Ω))
      Finset.univ_nonempty E, ← Finset.expect_add_distrib]
    simp only [Finset.expect, NNRat.smul_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => by
      simpa only [Finset.expect, NNRat.smul_def] using hy (s z) b) (by positivity)
  change D a b ≤ p⁻¹ ^ 2 * (𝔼 z : Ω, 𝔼 w : Ω, D (s z) (s w)) + _
  calc
    _ ≤ _ := hx a b
    _ ≤ p⁻¹ * (p⁻¹ * (𝔼 z : Ω, 𝔼 w : Ω, D (s z) (s w)) + E) + E :=
      add_le_add_left (mul_le_mul_of_nonneg_left hmean (inv_nonneg.mpr hp.le)) _
    _ = _ := by unfold E; ring

end

end HaltingLCS.DetectingSupport
