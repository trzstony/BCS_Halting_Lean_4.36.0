module
public import Papers.LowTotalDegree.BCSHalting.CornerLocalConjugation
public import Papers.LowTotalDegree.BCSHalting.CenterSignRounding
import Mathlib.Tactic

/-! Replacing a compressed conjugation by the polar corner action
costs at most twice the polar error on the same contraction. Projection
onto the actual center is nonexpansive in the trace norm. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CornerPolarConjugation
open Matrix SlofstraSixRows EffectiveConjugationError PolarCornerError
open CornerWordTransport CenterSignRounding
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

theorem compressed_conjugation (Q X : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hleft : (1 - Xᴴ * X).PosSemidef) (hright : (1 - X * Xᴴ).PosSemidef)
    (U : unitary M) (V : CornerUnitary Q) :
    ‖Q * ((U : M) * X * (U : M)ᴴ) * Q - V.val * X * V.valᴴ‖ ≤
      2 * ‖Q * (U : M) - V.val‖ := by
  let A := Q * (U : M)
  let B := V.val
  have hA : Aᴴ = (U : M)ᴴ * Q := by dsimp [A]; rw [conjTranspose_mul, hQ.eq]
  have hp : (1 - Q).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
    have he : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      simp [conjTranspose_sub, hQ.eq, sub_mul, mul_sub, hQQ]
    simpa only [he] using h
  have hq : (1 - Q * Qᴴ).PosSemidef := by rwa [hQ.eq, hQQ]
  have hb : (1 - Bᴴ * B).PosSemidef := by rw [V.gram]; exact hp
  have h₁ : ‖(A - B) * X * Aᴴ‖ ≤ ‖A - B‖ := by
    rw [hA, ← Matrix.mul_assoc]
    refine (right_contraction Q _ hq).trans ?_
    rw [show ‖(A - B) * X * (U : M)ᴴ‖ = ‖(A - B) * X‖ from
      frobenius_mul_unitary (star U) _]
    exact right_contraction X _ hright
  have h₂ : ‖B * (X * (Aᴴ - Bᴴ))‖ ≤ ‖A - B‖ := by
    refine (left_contraction B _ hb).trans ((left_contraction X _ hleft).trans_eq ?_)
    rw [← conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
  have he : A * X * Aᴴ - B * X * Bᴴ =
      (A - B) * X * Aᴴ + B * (X * (Aᴴ - Bᴴ)) := by noncomm_ring
  have hn : Q * ((U : M) * X * (U : M)ᴴ) * Q = A * X * Aᴴ := by
    rw [hA]
    simp only [A, Matrix.mul_assoc]
  rw [hn, he, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

variable {J : Type} [Fintype J] [DecidableEq J] (C : Atoms J n)

theorem center_sub (X Y : M) : center C (X - Y) = center C X - center C Y := by
  rw [center, center, center, form_sub]
  congr 1
  funext j
  simp only [coeff, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_div]

theorem center_norm_sq (X : M) :
    ‖X‖ ^ 2 = ‖center C X‖ ^ 2 + ‖X - center C X‖ ^ 2 := by
  have hh := trace_mean_residual C (coeff C X) X
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hh
  change (center C X * X).trace.re - (center C X * center C X).trace.re = 0 at hh
  have hz := (form_hermitian C (coeff C X)).eq
  change (center C X)ᴴ = center C X at hz
  rw [square_difference X (center C X), hz]
  have hn : ‖center C X‖ ^ 2 = (center C X * center C X).trace.re := by
    rw [norm_sq_gram, hz]
  linarith only [hn, hh]

theorem center_norm_le (X : M) : ‖center C X‖ ≤ ‖X‖ := by
  have hh := center_norm_sq C X
  nlinarith only [sq_nonneg ‖X - center C X‖, hh, norm_nonneg (center C X), norm_nonneg X]

theorem center_compressed_conjugation (Q X : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hleft : (1 - Xᴴ * X).PosSemidef) (hright : (1 - X * Xᴴ).PosSemidef)
    (U : unitary M) (V : CornerUnitary Q) :
    ‖center C (Q * ((U : M) * X * (U : M)ᴴ) * Q) - center C (V.val * X * V.valᴴ)‖ ≤
      2 * ‖Q * (U : M) - V.val‖ := by
  rw [← center_sub]
  exact (center_norm_le C _).trans (compressed_conjugation Q X hQ hQQ hleft hright U V)

end Papers.LowTotalDegree.BCSHalting.CornerPolarConjugation
