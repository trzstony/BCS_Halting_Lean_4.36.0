module

public import Papers.LowTotalDegree.RevisedTensor.DiagonalFractions
public import Papers.LowTotalDegree.RevisedTensor.FourCopyTrace
import Mathlib.Tactic

/-! The four-position comparison in a real eigenbasis of the auxiliary test. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder

variable {I N : Type*} [Fintype N]

lemma hsSquare_nonneg (B : Matrix N N ℂ) : 0 ≤ hsSquare B :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self B).trace_nonneg).1

lemma hsSquare_adjoint (B : Matrix N N ℂ) : hsSquare Bᴴ = hsSquare B := by
  rw [hsSquare, conjTranspose_conjTranspose, trace_mul_comm B, hsSquare]

lemma hsSquare_real_smul (r : ℝ) (B : Matrix N N ℂ) :
    hsSquare ((r : ℂ) • B) = r ^ 2 * hsSquare B := by
  simp only [hsSquare, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

variable (W : I → Matrix N N ℂ) (K : Matrix N N ℂ)

def pairProduct (i j : I) : Matrix N N ℂ := W i * K * W j
def tripleProduct (i j k : I) : Matrix N N ℂ := pairProduct W K i j * K * W k
def quadProduct (i j k l : I) : Matrix N N ℂ := tripleProduct W K i j k * K * W l

lemma pairProduct_adjoint (hW : ∀ i, (W i).IsHermitian) (hK : K.IsHermitian) (i j : I) :
    (pairProduct W K i j)ᴴ = pairProduct W K j i := by
  simp only [pairProduct, Matrix.conjTranspose_mul, (hW _).eq, hK.eq, Matrix.mul_assoc]

lemma tripleProduct_adjoint (hW : ∀ i, (W i).IsHermitian) (hK : K.IsHermitian)
    (i j k : I) :
    (tripleProduct W K i j k)ᴴ = tripleProduct W K k j i := by
  simp only [tripleProduct, Matrix.conjTranspose_mul, (hW _).eq, hK.eq,
    pairProduct, Matrix.mul_assoc]

lemma quadProduct_adjoint (hW : ∀ i, (W i).IsHermitian) (hK : K.IsHermitian)
    (i j k l : I) :
    (quadProduct W K i j k l)ᴴ = quadProduct W K l k j i := by
  simp only [quadProduct, Matrix.conjTranspose_mul, (hW _).eq, hK.eq,
    tripleProduct, pairProduct, Matrix.mul_assoc]

lemma quadProduct_factor (i j k l : I) :
    quadProduct W K i j k l = pairProduct W K i j * K * pairProduct W K k l := by
  simp only [quadProduct, tripleProduct, pairProduct, Matrix.mul_assoc]

noncomputable def midWeight (d : I → ℝ) (i j k : I) : ℝ :=
  d j / (d i + d j + d k)

noncomputable def outerWeight (d : I → ℝ) (i j k : I) : ℝ :=
  d k / (d i + d j + d k)

variable [Fintype I]

noncomputable def tripleMiddle (d : I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, midWeight d i j k * hsSquare (tripleProduct W K i j k)

noncomputable def tripleOuter (d : I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, outerWeight d i j k * hsSquare (tripleProduct W K i j k)

noncomputable def quadCross (d : I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    (d j / (d i + d j)) * (d k / (d k + d l)) * hsSquare (quadProduct W K i j k l)

lemma sum_reverse_triple (f : I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, f i j k := sum_comm
    _ = ∑ j, ∑ k, ∑ i, f i j k := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- Reversing the four tensor positions in a nested finite sum. -/
lemma sum_reverse_quad (f : I → I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ l, ∑ k, ∑ j, ∑ i, f i j k l := by
  calc
    _ = ∑ i, ∑ l, ∑ k, ∑ j, f i j k l :=
      sum_congr rfl fun i _ => sum_reverse_triple (f i)
    _ = ∑ l, ∑ i, ∑ k, ∑ j, f i j k l := sum_comm
    _ = ∑ l, ∑ k, ∑ i, ∑ j, f i j k l := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- Applying the scalar comparison and the two marginal contractions (M15).
Reflection lets one prove both contractions by appending on the same side. -/
theorem quad_cross_le [DecidableEq N] (hW : ∀ i, (W i).IsHermitian)
    (hK : K.IsHermitian) (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (hL : (1 - ∑ l, (K * W l) * (K * W l)ᴴ).PosSemidef) :
    quadCross W K d ≤ 2 * tripleMiddle W K d := by
  let A := ∑ i, ∑ j, ∑ k, ∑ l, midWeight d i j k * hsSquare (quadProduct W K i j k l)
  let B := ∑ i, ∑ j, ∑ k, ∑ l, midWeight d j k l * hsSquare (quadProduct W K i j k l)
  have hab : A = B := by
    dsimp only [A, B]
    rw [sum_reverse_quad fun i j k l => midWeight d i j k * hsSquare (quadProduct W K i j k l)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    rw [← quadProduct_adjoint W K hW hK i j k l, hsSquare_adjoint]
    simp only [midWeight]
    rw [show d l + d k + d j = d j + d k + d l by ring]
  have ha : A ≤ tripleMiddle W K d := by
    dsimp only [A, tripleMiddle]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _
      (div_nonneg (hd j).le (add_pos (add_pos (hd i) (hd j)) (hd k)).le)
    simpa only [quadProduct, Matrix.mul_assoc] using
      hs_append_le (fun l => K * W l) (tripleProduct W K i j k) hL
  have h := four_position_score_le d hd
    (fun i j k l => hsSquare (quadProduct W K i j k l)) (fun _ _ _ _ => hsSquare_nonneg _)
  simp only [add_mul, Finset.sum_add_distrib] at h
  change quadCross W K d ≤ A + B at h
  linarith

/-- The complementary pair scores factor into the trace pairing of one reflected
list with itself. The diagonal score of the pair is exactly half its norm. -/
theorem quad_cross_ge [DecidableEq N] (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (hn : (X * X).trace.re = 1)
    (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    (∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j)) ^ 2 / 4 ≤ quadCross W X⁻¹ d := by
  let f (i j : I) := d j / (d i + d j)
  have hf (i j : I) : 0 ≤ f i j := div_nonneg (hd j).le (add_pos (hd i) (hd j)).le
  let V (p : I × I) := ((Real.sqrt (f p.1 p.2) : ℝ) : ℂ) • pairProduct W X⁻¹ p.1 p.2
  have hK : X⁻¹.IsHermitian := hX.posSemidef.inv.isHermitian
  have href (i j : I) :
      hsSquare (pairProduct W X⁻¹ i j) = hsSquare (pairProduct W X⁻¹ j i) := by
    rw [← pairProduct_adjoint W X⁻¹ hW hK i j, hsSquare_adjoint]
  have hmass : (∑ p, hsSquare (V p)) =
      (∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j)) / 2 := by
    simp only [V, Fintype.sum_prod_type, hsSquare_real_smul, Real.sq_sqrt (hf _ _)]
    exact reflected_pair_score d hd _ href
  have h := reflected_hs_lower V hX hn _ hmass
  have ht (i j k l : I) :
      hsSquare (V (i, j) * X⁻¹ * (V (l, k))ᴴ) =
        f i j * f l k * hsSquare (quadProduct W X⁻¹ i j k l) := by
    simp only [V, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      pairProduct_adjoint W X⁻¹ hW hK, Matrix.smul_mul, Matrix.mul_smul, hsSquare_real_smul,
      Real.sq_sqrt (hf _ _), quadProduct_factor, mul_assoc]
    rw [mul_left_comm]
  simp only [Fintype.sum_prod_type] at h
  have he : (∑ i, ∑ j, ∑ l, ∑ k, hsSquare (V (i,j) * X⁻¹ * (V (l,k))ᴴ)) =
      quadCross W X⁻¹ d := by
    unfold quadCross
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [ht]
    simp only [f, add_comm (d l) (d k)]
  rwa [he] at h

/-- The two outer fractions have equal expectation after reflection; adding the middle
fraction gives the full squared norm of the triple. -/
theorem triple_split (hW : ∀ i, (W i).IsHermitian) (hK : K.IsHermitian)
    (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    2 * tripleOuter W K d + tripleMiddle W K d =
      ∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W K i j k) := by
  let A := ∑ i, ∑ j, ∑ k,
    (d i / (d i + d j + d k)) * hsSquare (tripleProduct W K i j k)
  have ha : A = tripleOuter W K d := by
    dsimp only [A, tripleOuter]
    rw [sum_reverse_triple fun i j k =>
      (d i / (d i + d j + d k)) * hsSquare (tripleProduct W K i j k)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [← tripleProduct_adjoint W K hW hK i j k, hsSquare_adjoint]
    simp only [outerWeight]
    rw [show d k + d j + d i = d i + d j + d k by ring]
  rw [two_mul]
  nth_rw 1 [← ha]
  rw [add_assoc]
  simp only [A, tripleOuter, tripleMiddle, ← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have hpos : 0 < d i + d j + d k := add_pos (add_pos (hd i) (hd j)) (hd k)
  simp only [outerWeight, midWeight, ← add_div]
  rw [show d i + (d k + d j) = d i + d j + d k by ring, div_self hpos.ne', one_mul]

/-- Four-copy estimate for the actual products of the Hermitian list. This is the
diagonal-coordinate statement, before the Fourier-free spectral change of basis. -/
theorem four_copy_bound [DecidableEq N] (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (hn : (X * X).trace.re = 1)
    (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (hL : (1 - ∑ l, (X⁻¹ * W l) * (X⁻¹ * W l)ᴴ).PosSemidef) :
    let n₂ := ∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j)
    let n₃ := ∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W X⁻¹ i j k)
    n₂ ^ 2 / 8 ≤ tripleMiddle W X⁻¹ d ∧
      tripleOuter W X⁻¹ d ≤ n₃ / 2 - n₂ ^ 2 / 16 := by
  dsimp only
  have h₁ := quad_cross_le W X⁻¹ hW hX.posSemidef.inv.isHermitian d hd hL
  have h₂ := quad_cross_ge W hW hX hn d hd
  have h₃ := triple_split W X⁻¹ hW hX.posSemidef.inv.isHermitian d hd
  constructor <;> linarith

/-- The marginal bound in the paper implies the append contraction premise. -/
theorem four_copy_bound_of_marginal [DecidableEq N] (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (hn : (X * X).trace.re = 1)
    (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (hA : (X * X - ∑ l, W l * W l).PosSemidef) :
    let n₂ := ∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j)
    let n₃ := ∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W X⁻¹ i j k)
    n₂ ^ 2 / 8 ≤ tripleMiddle W X⁻¹ d ∧
      tripleOuter W X⁻¹ d ≤ n₃ / 2 - n₂ ^ 2 / 16 := by
  apply four_copy_bound W hW hX hn d hd
  have h := hA.conjTranspose_mul_mul_same X⁻¹
  have hdet := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hInv : X⁻¹ * (X * X) * X⁻¹ = 1 := by
    rw [← Matrix.mul_assoc X⁻¹ X X, Matrix.nonsing_inv_mul _ hdet, one_mul,
      Matrix.mul_nonsing_inv _ hdet]
  rw [hX.posSemidef.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, hInv,
    Matrix.mul_sum, Matrix.sum_mul] at h
  convert h using 1
  simp only [Matrix.conjTranspose_mul, (hW _).eq, hX.posSemidef.inv.isHermitian.eq,
    Matrix.mul_assoc]

/-- The lower third-position estimate (M14) is inconsistent with the actual
four-copy bounds under the pair mass and marginal conditions. -/
theorem four_copy_contradiction [DecidableEq N] (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (hn : (X * X).trace.re = 1)
    (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (hA : (X * X - ∑ l, W l * W l).PosSemidef)
    (hm : 1 - 2 * (1 / 100000 : ℝ) ≤ ∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j))
    (h₃ : (∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W X⁻¹ i j k)) ≤ 1)
    (hl : (480 : ℝ) / 1000 < tripleOuter W X⁻¹ d) : False := by
  have h := four_copy_bound_of_marginal W hW hX hn d hd hA
  dsimp only at h
  exact outer_bounds_incompatible hl (triple_split W X⁻¹ hW hX.posSemidef.inv.isHermitian d hd)
    h.1 hm h₃

end Papers.LowTotalDegree.RevisedTensor
