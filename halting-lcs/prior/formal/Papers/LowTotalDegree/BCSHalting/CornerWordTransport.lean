module
public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
import Mathlib.Tactic

/-! Two-sided word telescoping in a fixed projection corner. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CornerWordTransport
open Matrix SlofstraSixRows EffectiveConjugationError PolarCornerError
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder
variable {n α : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

structure CornerUnitary (Q : M) where
  val : M
  left : Q * val = val
  right : val * Q = val
  gram : valᴴ * val = Q
  cogram : val * valᴴ = Q

noncomputable def identity (Q : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    CornerUnitary Q :=
  ⟨Q, hQQ, hQQ, by rwa [hQ.eq], by rwa [hQ.eq]⟩

noncomputable def product {Q : M} (a b : CornerUnitary Q) :
    CornerUnitary Q where
  val := a.val * b.val
  left := by rw [← Matrix.mul_assoc, a.left]
  right := by rw [Matrix.mul_assoc, b.right]
  gram := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.valᴴ, a.gram,
      b.left, b.gram]
  cogram := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc b.val, b.cogram, ← Matrix.mul_assoc,
      a.right, a.cogram]

noncomputable def word {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (v : α → CornerUnitary Q) (l : List α) : CornerUnitary Q :=
  l.foldr (fun a b => product (v a) b) (identity Q hQ hQQ)

theorem word_right_error {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U : α → unitary M) (v : α → CornerUnitary Q) (l : List α) :
    ‖((l.map U).prod : M) * Q - (word hQ hQQ v l).val‖ ≤
      (l.map (fun a => ‖(U a : M) * Q - (v a).val‖)).sum := by
  have hD : (1 - Q).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
    have he : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      simp [conjTranspose_sub, hQ.eq, sub_mul, mul_sub, hQQ]
    rwa [he] at h
  induction l with
  | nil => simp [word, identity]
  | cons a l ih =>
    let B := (word hQ hQQ v l).val
    let X : M := (l.map U).prod
    let A₀ : M := U a
    let V := (v a).val
    change ‖A₀ * X * Q - V * B‖ ≤ ‖A₀ * Q - V‖ +
      (l.map (fun a => ‖(U a : M) * Q - (v a).val‖)).sum
    have he : A₀ * X * Q - V * B = A₀ * (X * Q - B) + (A₀ * Q - V) * B := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A₀ Q B, (word hQ hQQ v l).left]
      noncomm_ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [show ‖A₀ * (X * Q - B)‖ = ‖X * Q - B‖ from frobenius_unitary_mul (U a) _]
    have hB : (1 - B * Bᴴ).PosSemidef := by
      rw [show B * Bᴴ = Q from (word hQ hQQ v l).cogram]
      exact hD
    linarith [ih, right_contraction B (A₀ * Q - V) hB]

theorem word_left_error {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U : α → unitary M) (v : α → CornerUnitary Q) (l : List α) :
    ‖Q * ((l.map U).prod : M) - (word hQ hQQ v l).val‖ ≤
      (l.map (fun a => ‖Q * (U a : M) - (v a).val‖)).sum := by
  have hD : (1 - Q).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
    have he : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      simp [conjTranspose_sub, hQ.eq, sub_mul, mul_sub, hQQ]
    rwa [he] at h
  induction l with
  | nil => simp [word, identity]
  | cons a l ih =>
    let B := (word hQ hQQ v l).val
    let X : M := (l.map U).prod
    let A₀ : M := U a
    let V := (v a).val
    change ‖Q * (A₀ * X) - V * B‖ ≤ ‖Q * A₀ - V‖ +
      (l.map (fun a => ‖Q * (U a : M) - (v a).val‖)).sum
    have he : Q * (A₀ * X) - V * B = (Q * A₀ - V) * X + V * (Q * X - B) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc V Q X, (v a).right]
      noncomm_ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [show ‖(Q * A₀ - V) * X‖ = ‖Q * A₀ - V‖ from
      frobenius_mul_unitary (l.map U).prod _]
    have hV : (1 - Vᴴ * V).PosSemidef := by rw [show Vᴴ * V = Q from (v a).gram]; exact hD
    linarith [ih, left_contraction V (Q * X - B) hV]

end Papers.LowTotalDegree.BCSHalting.CornerWordTransport
