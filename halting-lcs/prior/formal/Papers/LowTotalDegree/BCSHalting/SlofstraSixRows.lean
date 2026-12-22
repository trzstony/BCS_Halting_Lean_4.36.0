module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! Quantitative reverse certificate for the final six rows in equation (4.1)
of Slofstra's construction. The metric hypotheses are essential: a one-sided
state-dependent seminorm cannot be substituted. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.SlofstraSixRows

variable {G : Type} [Group G]

/-- The six row errors bound the recovered conjugacy error in any
bi-invariant distance (including normalized Hilbert–Schmidt on unitaries).
Only the involution identities actually used by the reverse argument are
needed. The two-sided metric laws are kept explicit. -/
theorem conjugacy_defect_le (dist : G → G → ℝ)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (symm : ∀ x y, dist x y = dist y x)
    (left : ∀ g x y, dist (g * x) (g * y) = dist x y)
    (right : ∀ g x y, dist (x * g) (y * g) = dist x y)
    (a b c p q r s t u v : G)
    (ha : a * a = 1) (hb : b * b = 1) (hq : q * q = 1)
    (hr : r * r = 1) (ht : t * t = 1) (hu : u * u = 1) (hv : v * v = 1) :
    dist (a * b * a) c ≤ dist (a * p * q) 1 + dist (b * q * r) 1 +
      dist (r * s * t) 1 + dist (a * t * u) 1 + dist (c * u * v) 1 +
      dist (p * s * v) 1 := by
  have replace (x y z : G) (hx : x * x = 1) :
      dist x (y * z) = dist (x * y * z) 1 := by
    rw [← left x x (y * z), hx, symm 1, mul_assoc]
  have mul_dist (x y z w : G) :
      dist (x * y) (z * w) ≤ dist x z + dist y w := by
    simpa only [right y x z, left z y w] using
      triangle (x * y) (z * y) (z * w)
  have hfirst := mul_dist (a * b) a ((p * q) * (q * r)) (t * u)
  have hpair := mul_dist a b (p * q) (q * r)
  rw [replace a p q ha, replace b q r hb] at hpair
  rw [replace a t u ha] at hfirst
  have hcancel : (p * q) * (q * r) * (t * u) = p * (r * t) * u := by
    calc
      _ = p * ((q * q) * r) * (t * u) := by simp only [mul_assoc]
      _ = _ := by simp only [hq, one_mul, mul_assoc]
  rw [hcancel] at hfirst
  have hrt : dist (r * t) s = dist (r * s * t) 1 := by
    rw [← right t (r * t) s, mul_assoc r, ht, mul_one, ← left r r (s * t),
      hr, symm 1, mul_assoc]
  have hps : dist (p * s) v = dist (p * s * v) 1 := by
    rw [← right v (p * s) v, hv]
  have hvu : dist (v * u) c = dist (c * u * v) 1 := by
    rw [← right u (v * u) c, mul_assoc v, hu, mul_one, ← right v v (c * u),
      hv, symm 1]
  have hmid : dist (p * (r * t) * u) (p * s * u) = dist (r * s * t) 1 := by
    rw [right u, left p, hrt]
  have hlast : dist (p * s * u) (v * u) = dist (p * s * v) 1 := by
    rw [right u, hps]
  linarith only [hpair, hfirst, triangle (a * b * a) (p * (r * t) * u) c,
    triangle (p * (r * t) * u) (p * s * u) c, triangle (p * s * u) (v * u) c,
    hmid, hlast, hvu]

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

theorem frobenius_eq_sqrt_trace (A : Matrix n n ℂ) :
    ‖A‖ = Real.sqrt (Matrix.trace (Aᴴ * A)).re := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  simp only [Real.rpow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Complex.re_sum, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem frobenius_unitary_mul (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    ‖(U : Matrix n n ℂ) * A‖ = ‖A‖ := by
  have hu : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  rw [frobenius_eq_sqrt_trace, frobenius_eq_sqrt_trace A, Matrix.conjTranspose_mul]
  have h : Aᴴ * (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * A) =
      Aᴴ * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * A := by
    simp only [mul_assoc]
  rw [h, hu, mul_one]

theorem frobenius_mul_unitary (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    ‖A * (U : Matrix n n ℂ)‖ = ‖A‖ := by
  have hu : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  rw [frobenius_eq_sqrt_trace, frobenius_eq_sqrt_trace A, Matrix.conjTranspose_mul]
  have h : ((U : Matrix n n ℂ)ᴴ * Aᴴ) * (A * (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ)ᴴ * ((Aᴴ * A) * (U : Matrix n n ℂ)) := by
    simp only [mul_assoc]
  rw [h, Matrix.trace_mul_comm ((U : Matrix n n ℂ)ᴴ), mul_assoc, hu, mul_one]

/-- Normalized Hilbert–Schmidt distance, used after tracial rounding. -/
noncomputable def hsDistance (U V : unitary (Matrix n n ℂ)) : ℝ :=
  ‖(U : Matrix n n ℂ) - (V : Matrix n n ℂ)‖ / Real.sqrt (Fintype.card n : ℝ)

theorem hsDistance_triangle (U V W : unitary (Matrix n n ℂ)) :
    hsDistance U W ≤ hsDistance U V + hsDistance V W := by
  unfold hsDistance
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [dist_eq_norm] using
    dist_triangle (U : Matrix n n ℂ) (V : Matrix n n ℂ) (W : Matrix n n ℂ)

theorem hsDistance_symm (U V : unitary (Matrix n n ℂ)) :
    hsDistance U V = hsDistance V U := by
  unfold hsDistance
  rw [norm_sub_rev]

theorem hsDistance_left (G U V : unitary (Matrix n n ℂ)) :
    hsDistance (G * U) (G * V) = hsDistance U V := by
  change ‖(G : Matrix n n ℂ) * U - (G : Matrix n n ℂ) * V‖ / _ =
    ‖(U : Matrix n n ℂ) - V‖ / _
  rw [← mul_sub, frobenius_unitary_mul]

theorem hsDistance_right (G U V : unitary (Matrix n n ℂ)) :
    hsDistance (U * G) (V * G) = hsDistance U V := by
  change ‖(U : Matrix n n ℂ) * G - (V : Matrix n n ℂ) * G‖ / _ =
    ‖(U : Matrix n n ℂ) - V‖ / _
  rw [← sub_mul, frobenius_mul_unitary]

/-- A local reverse error certificate in the manuscript's normalized norm.
This does not replace the forward extension or the tracial rounding step. -/
theorem hs_conjugacy_defect_le (a b c p q r s t u v : unitary (Matrix n n ℂ))
    (ha : a * a = 1) (hb : b * b = 1) (hq : q * q = 1)
    (hr : r * r = 1) (ht : t * t = 1) (hu : u * u = 1) (hv : v * v = 1) :
    hsDistance (a * b * a) c ≤ hsDistance (a * p * q) 1 + hsDistance (b * q * r) 1 +
      hsDistance (r * s * t) 1 + hsDistance (a * t * u) 1 + hsDistance (c * u * v) 1 +
      hsDistance (p * s * v) 1 :=
  conjugacy_defect_le hsDistance hsDistance_triangle hsDistance_symm
    hsDistance_left hsDistance_right a b c p q r s t u v ha hb hq hr ht hu hv

end Papers.LowTotalDegree.BCSHalting.SlofstraSixRows
