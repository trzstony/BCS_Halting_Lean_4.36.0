module

public import Papers.LowTotalDegree.RevisedTensor.LeftHistory
import Mathlib.Tactic

/-! The central inverse root can be replaced inside the two-column list in (M14). -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {I N : Type*} [Fintype I] [Fintype N]

open scoped Classical in
theorem challengerRoot_difference_mass (W : I → Matrix N N ℂ)
    (hW : ∀ i, (W i).IsHermitian) {K R : Matrix N N ℂ}
    (hK : K.IsHermitian) (hR : R.IsHermitian) :
    let A := ∑ i, W i * W i
    (∑ i, ∑ j, rectSquare (challengerPair W R i j - challengerPair W K i j)) =
      rectSquare (CFC.sqrt A * (R - K) * CFC.sqrt A) := by
  let A := ∑ i, W i * W i
  let B := CFC.sqrt A
  let E := R - K
  have hA : A.PosSemidef := Matrix.posSemidef_sum _ fun i _ => by
    simpa only [(hW i).eq] using Matrix.posSemidef_conjTranspose_mul_self (W i)
  have hB : B.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hBB : B * B = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hE : E.IsHermitian := hR.sub hK
  have hp (i j : I) : challengerPair W R i j - challengerPair W K i j =
      challengerPair W E i j := by
    simp only [challengerPair, E, Matrix.mul_sub, Matrix.sub_mul]
  simp only [hp, challengerPair_mass_exact W hE hW]
  change (A * (E * A * E)).trace.re = rectSquare (B * E * B)
  unfold rectSquare
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB.eq, hE.eq]
  congr 1
  calc
    _ = (B * (B * (E * A * E))).trace := by rw [← Matrix.mul_assoc B B, hBB]
    _ = ((B * (E * A * E)) * B).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [← hBB]; simp only [Matrix.mul_assoc]

set_option maxHeartbeats 600000 in
-- Normalize the two inverse identities and their noncommuting sandwich products.
omit [Fintype I] in
theorem centralSandwich_contraction [DecidableEq N] {A X Y : Matrix N N ℂ}
    (hA : A.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hXA : (X * X - A).PosSemidef) (hYA : (Y * Y - A).PosSemidef) :
    rectSquare (CFC.sqrt A * (Y⁻¹ - X⁻¹) * CFC.sqrt A) ≤ rectSquare (X - Y) := by
  let B := CFC.sqrt A
  have hb : B.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hbb : B * B = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hx : (X⁻¹).IsHermitian := hX.posSemidef.inv.isHermitian
  have hy : (Y⁻¹).IsHermitian := hY.posSemidef.inv.isHermitian
  have hxd := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hyd := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
  have leftCap : (1 - (B * X⁻¹)ᴴ * (B * X⁻¹)).PosSemidef := by
    have hs := hXA.mul_mul_conjTranspose_same X⁻¹
    simp only [Matrix.conjTranspose_mul, hx.eq, hb.eq] at hs ⊢
    have he : X⁻¹ * (X * X - A) * X⁻¹ = 1 - X⁻¹ * B * (B * X⁻¹) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc X⁻¹ X X,
        Matrix.nonsing_inv_mul X hxd, Matrix.one_mul, Matrix.mul_nonsing_inv X hxd]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B B, hbb]
    rwa [he] at hs
  have rightCap : (1 - (Y⁻¹ * B) * (Y⁻¹ * B)ᴴ).PosSemidef := by
    have hs := hYA.mul_mul_conjTranspose_same Y⁻¹
    simp only [Matrix.conjTranspose_mul, hy.eq, hb.eq] at hs ⊢
    have he : Y⁻¹ * (Y * Y - A) * Y⁻¹ = 1 - Y⁻¹ * B * (B * Y⁻¹) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Y⁻¹ Y Y,
        Matrix.nonsing_inv_mul Y hyd, Matrix.one_mul, Matrix.mul_nonsing_inv Y hyd]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B B, hbb]
    rwa [he] at hs
  have he : X⁻¹ * (X - Y) * Y⁻¹ = Y⁻¹ - X⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul X hxd, Matrix.one_mul,
      Matrix.mul_assoc X⁻¹ Y Y⁻¹, Matrix.mul_nonsing_inv Y hyd, Matrix.mul_one]
  have hprod : B * (Y⁻¹ - X⁻¹) * B = (B * X⁻¹) * ((X - Y) * (Y⁻¹ * B)) := by
    rw [← he]
    simp only [Matrix.mul_assoc]
  change rectSquare (B * (Y⁻¹ - X⁻¹) * B) ≤ _
  rw [hprod]
  have hright := rectSquare_right_contraction (Y⁻¹ * B)ᴴ (X - Y)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using rightCap)
  exact (rectSquare_left_contraction _ _ leftCap).trans
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hright)

omit [Fintype I] in
open scoped Classical in
theorem centralRoot_distance {A X : Matrix N N ℂ} (hA : A.PosSemidef)
    (hX : X.PosDef) (hcap : (X * X - A).PosSemidef)
    (ht : (X * X).trace.re = 1) {s : ℝ} (hs : 0 < s) :
    let Y := CFC.sqrt (A + ((s ^ 2 : ℝ) : ℂ) • (X * X))
    √(rectSquare (X - Y)) ≤ √(1 - A.trace.re) + s := by
  let ρ := X * X
  let Y := CFC.sqrt (A + ((s ^ 2 : ℝ) : ℂ) • ρ)
  let Z := CFC.sqrt (ρ + ((s ^ 2 : ℝ) : ℂ) • ρ)
  have hρ : ρ.PosSemidef := by
    simpa only [ρ, hX.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  have hsc : (((s ^ 2 : ℝ) : ℂ) • ρ).PosSemidef :=
    hρ.smul (by exact_mod_cast sq_nonneg s)
  have hY : Y.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hZ : Z.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hy : Y * Y = A + ((s ^ 2 : ℝ) : ℂ) • ρ :=
    CFC.sqrt_mul_sqrt_self _ (hA.add hsc).nonneg
  have hz : Z * Z = ρ + ((s ^ 2 : ℝ) : ℂ) • ρ :=
    CFC.sqrt_mul_sqrt_self _ (hρ.add hsc).nonneg
  have hZX : Z * Z - X * X = ((s ^ 2 : ℝ) : ℂ) • ρ := by
    rw [hz]
    change ρ + _ - ρ = _
    abel
  have hZY : Z * Z - Y * Y = ρ - A := by
    rw [hz, hy]
    abel
  have hzx := root_change_trace hX.posSemidef hZ (by rwa [hZX])
  have hzy := root_change_trace hY hZ (by rwa [hZY])
  simp only [hZX, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ρ, ht, mul_one] at hzx
  simp only [hZY, Matrix.trace_sub, Complex.sub_re, ρ, ht] at hzy
  have htri := rectSquare_weighted_triangle (fun _ : Unit => (1 : ℝ))
    (fun _ => zero_le_one) (fun _ (_ : Unit) => -(Z - X)) (fun _ _ => Z - Y)
  have he : -(Z - X) + (Z - Y) = X - Y := by abel
  simp only [Fintype.sum_unique, one_mul, he, rectSquare, Matrix.conjTranspose_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg] at htri
  have hx := Real.sqrt_le_sqrt hzx
  rw [Real.sqrt_sq hs.le] at hx
  exact htri.trans ((add_le_add hx (Real.sqrt_le_sqrt hzy)).trans_eq (add_comm _ _))

/-- Exact replacement cost stated in the manuscript, with no commutation assumption. -/
theorem challengerRoot_central_replacement [DecidableEq N] (W : I → Matrix N N ℂ)
    (hW : ∀ i, (W i).IsHermitian) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1) (hcap : (X * X - ∑ i, W i * W i).PosSemidef)
    {s : ℝ} (hs : 0 < s) :
    let A := ∑ i, W i * W i
    let R := challengerRoot A (X * X) s
    √(∑ i, ∑ j, rectSquare (challengerPair W R i j - challengerPair W X⁻¹ i j))
      ≤ √(1 - A.trace.re) + s := by
  let A := ∑ i, W i * W i
  let ρ := X * X
  let F := A + ((s ^ 2 : ℝ) : ℂ) • ρ
  let Y := CFC.sqrt F
  have hA : A.PosSemidef := Matrix.posSemidef_sum _ fun i _ => by
    simpa only [(hW i).eq] using Matrix.posSemidef_conjTranspose_mul_self (W i)
  have hρ : ρ.PosDef := by
    simpa only [ρ, hX.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hF : F.PosDef := challenger_regularizer_pd A ρ hA hρ hs
  have hY : Y.PosDef := (CFC.sqrt_nonneg _).posSemidef.posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det Y).mpr (sqrt_det_unit_of_posDef hF))
  have hy : Y * Y = F := CFC.sqrt_mul_sqrt_self F hF.posSemidef.nonneg
  have hYA : (Y * Y - A).PosSemidef := by
    rw [hy, show F - A = ((s ^ 2 : ℝ) : ℂ) • ρ by dsimp only [F]; abel]
    exact hρ.posSemidef.smul (by exact_mod_cast sq_nonneg s)
  change √(∑ i, ∑ j, rectSquare (challengerPair W Y⁻¹ i j - challengerPair W X⁻¹ i j))
    ≤ √(1 - A.trace.re) + s
  rw [challengerRoot_difference_mass W hW hX.posSemidef.inv.isHermitian
    hY.posSemidef.inv.isHermitian]
  exact (Real.sqrt_le_sqrt (centralSandwich_contraction hA hX hY hcap hYA)).trans
    (centralRoot_distance hA hX hcap ht hs)

end Papers.LowTotalDegree.RevisedTensor
