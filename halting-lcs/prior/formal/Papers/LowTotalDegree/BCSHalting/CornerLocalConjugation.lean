module
public import Papers.LowTotalDegree.BCSHalting.PolarCornerBothSides
import Mathlib.Tactic

/-! Localizing conjugated generators to a polar corner with exact
4/2 cost and retaining uniformity on the corner unit ball. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CornerLocalConjugation
open Matrix SlofstraSixRows EffectiveConjugationError
open CornerWordTransport PolarCornerBothSides
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

def comm (A B : M) : M := A * B - B * A

theorem commutator_change (Q X T V : M)
    (hX₁ : Q * X = X) (hX₂ : X * Q = X)
    (hleft : (1 - Xᴴ * X).PosSemidef) (hright : (1 - X * Xᴴ).PosSemidef) :
    ‖comm T X - comm V X‖ ≤ ‖T * Q - V‖ + ‖Q * T - V‖ := by
  have he : comm T X - comm V X = (T * Q - V) * X - X * (Q * T - V) := by
    unfold comm
    rw [sub_mul, mul_sub, Matrix.mul_assoc T Q X, ← Matrix.mul_assoc X Q T, hX₁, hX₂]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans
    (add_le_add (right_contraction X _ hright) (left_contraction X _ hleft))

def adjointCorner {Q : M} (hQ : Q.IsHermitian) (v : CornerUnitary Q) : CornerUnitary Q where
  val := v.valᴴ
  left := by
    simpa only [conjTranspose_mul, hQ.eq] using congrArg Matrix.conjTranspose v.right
  right := by
    simpa only [conjTranspose_mul, hQ.eq] using congrArg Matrix.conjTranspose v.left
  gram := by simpa only [conjTranspose_conjTranspose] using v.cogram
  cogram := by simpa only [conjTranspose_conjTranspose] using v.gram

theorem normalize_conjugate (Q X : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hX₁ : Q * X = X) (hX₂ : X * Q = X)
    (hleft : (1 - Xᴴ * X).PosSemidef) (hright : (1 - X * Xᴴ).PosSemidef)
    (U W : unitary M) (u w : CornerUnitary Q)
    (huR : ‖(U : M) * Q - u.val‖ ≤ ‖comm (U : M) Q‖)
    (huL : ‖Q * (U : M) - u.val‖ ≤ ‖comm (U : M) Q‖)
    (hwR : ‖(W : M) * Q - w.val‖ ≤ ‖comm (W : M) Q‖)
    (hwL : ‖Q * (W : M) - w.val‖ ≤ ‖comm (W : M) Q‖) :
    ‖comm ((U : M) * (W : M) * (U : M)ᴴ) X -
      comm (u.val * w.val * u.valᴴ) X‖ ≤
      4 * ‖comm (U : M) Q‖ + 2 * ‖comm (W : M) Q‖ := by
  let f : Fin 3 → unitary M := ![U, W, star U]
  let g : Fin 3 → CornerUnitary Q := ![u, w, adjointCorner hQ u]
  let l : List (Fin 3) := [0, 1, 2]
  have hR := word_right_error hQ hQQ f g l
  have hL := word_left_error hQ hQQ f g l
  let T : M := (U : M) * (W : M) * (U : M)ᴴ
  let V := product (product u w) (adjointCorner hQ u)
  have hfn : ((l.map f).prod : M) = T := by
    change ((U * (W * (star U * 1)) : unitary M) : M) = T
    rw [mul_one]
    change (U : M) * ((W : M) * (U : M)ᴴ) = T
    exact (Matrix.mul_assoc _ _ _).symm
  have hgn : (word hQ hQQ g l).val = V.val := by
    change u.val * (w.val * (u.valᴴ * Q)) = u.val * w.val * u.valᴴ
    rw [show u.valᴴ * Q = u.valᴴ from (adjointCorner hQ u).right, Matrix.mul_assoc]
  rw [hfn, hgn] at hR hL
  change ‖T * Q - V.val‖ ≤
    ‖(U : M) * Q - u.val‖ + (‖(W : M) * Q - w.val‖ + (‖(U : M)ᴴ * Q - u.valᴴ‖ + 0)) at hR
  change ‖Q * T - V.val‖ ≤
    ‖Q * (U : M) - u.val‖ + (‖Q * (W : M) - w.val‖ + (‖Q * (U : M)ᴴ - u.valᴴ‖ + 0)) at hL
  have hstarL : ‖(U : M)ᴴ * Q - u.valᴴ‖ = ‖Q * (U : M) - u.val‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose (Q * (U : M) - u.val),
      conjTranspose_sub, conjTranspose_mul, hQ.eq]
  have hstarR : ‖Q * (U : M)ᴴ - u.valᴴ‖ = ‖(U : M) * Q - u.val‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose ((U : M) * Q - u.val),
      conjTranspose_sub, conjTranspose_mul, hQ.eq]
  rw [hstarL] at hR
  rw [hstarR] at hL
  have hdiff := commutator_change Q X T V.val hX₁ hX₂ hleft hright
  change ‖comm T X - comm V.val X‖ ≤ _
  linarith only [hdiff, hR, hL, huR, huL, hwR, hwL]

end Papers.LowTotalDegree.BCSHalting.CornerLocalConjugation
