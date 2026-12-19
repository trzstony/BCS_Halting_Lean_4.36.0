module

public import Papers.LowTotalDegree.BCSHalting.ALTStretchRectBlocks
public import Papers.LowTotalDegree.BCSHalting.ALTFullCoarea
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! Exact functional calculus for rectangular operators through their
Hermitian dilations. The odd threshold retains both signs at the cutoff. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTDilationFunctional

open Matrix Round ALTStretchRectBlocks ALTHermitianCoarea
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {h k : Type} [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k]

local notation "H" => Matrix h h ℂ
local notation "K" => Matrix k k ℂ
local notation "BigMat" => Matrix (h ⊕ k) (h ⊕ k) ℂ
local notation "A" => Matrix k h ℂ

def blockDiag : (H × K) →⋆ₐ[ℝ] BigMat where
  toFun z := Matrix.fromBlocks z.1 0 0 z.2
  map_one' := Matrix.fromBlocks_one
  map_mul' z w := by simp [Matrix.fromBlocks_multiply]
  map_zero' := Matrix.fromBlocks_zero
  map_add' z w := by simp [Matrix.fromBlocks_add]
  map_star' z := by simp [Matrix.fromBlocks_conjTranspose, Matrix.star_eq_conjTranspose]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change Matrix.fromBlocks (r • (1 : H)) 0 0 (r • (1 : K)) = r • (1 : BigMat)
    have he : r • (Matrix.fromBlocks (1 : H) 0 0 (1 : K) : BigMat) =
        Matrix.fromBlocks (r • (1 : H)) 0 0 (r • (1 : K)) := by
      simp only [Matrix.fromBlocks_smul, smul_zero]
    rwa [Matrix.fromBlocks_one, eq_comm] at he

theorem blockDiag_apply (X : H) (Y : K) :
    blockDiag (X, Y) = (Matrix.fromBlocks X 0 0 Y : BigMat) := rfl

theorem cfc_blockDiag (X : H) (Y : K) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (Matrix.fromBlocks X 0 0 Y : BigMat) = Matrix.fromBlocks (cfc f X) 0 0 (cfc f Y) := by
  classical
  let D : BigMat := Matrix.fromBlocks X 0 0 Y
  let S₀ := spectrum ℝ X ∪ spectrum ℝ Y ∪ spectrum ℝ D
  have hS₀ : S₀.Finite :=
    (X.finite_real_spectrum.union Y.finite_real_spectrum).union D.finite_real_spectrum
  let nodes := hS₀.toFinset
  let p := Lagrange.interpolate nodes (id : ℝ → ℝ) f
  have hp (x : ℝ) (hx : x ∈ S₀) : p.eval x = f x :=
    Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) (hS₀.mem_toFinset.mpr hx)
  have hD : D.IsHermitian := by
    change (Matrix.fromBlocks X 0 0 Y : BigMat)ᴴ = _
    simp [Matrix.fromBlocks_conjTranspose, hX.eq, hY.eq, D]
  have hx : cfc f X = Polynomial.aeval X p :=
    (cfc_congr fun x h => (hp x (Or.inl (Or.inl h))).symm).trans (cfc_polynomial p X hX)
  have hy : cfc f Y = Polynomial.aeval Y p :=
    (cfc_congr fun x h => (hp x (Or.inl (Or.inr h))).symm).trans (cfc_polynomial p Y hY)
  have hd : cfc f D = Polynomial.aeval D p :=
    (cfc_congr fun x h => (hp x (Or.inr h)).symm).trans (cfc_polynomial p D hD)
  have he : Polynomial.aeval (X, Y) p = (Polynomial.aeval X p, Polynomial.aeval Y p) :=
    Prod.ext (Polynomial.aeval_algHom_apply (AlgHom.fst ℝ H K) (X, Y) p).symm
      (Polynomial.aeval_algHom_apply (AlgHom.snd ℝ H K) (X, Y) p).symm
  change cfc f D = _
  rw [hd, hx, hy]
  change Polynomial.aeval (blockDiag (X, Y)) p = blockDiag (_, _)
  rw [Polynomial.aeval_algHom_apply, he]

def dilation (F : A) : BigMat := Matrix.fromBlocks 0 Fᴴ F 0

omit [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] in
theorem dilation_hermitian (F : A) : (dilation F).IsHermitian := by
  change (dilation F)ᴴ = dilation F
  simp [dilation, Matrix.fromBlocks_conjTranspose]

theorem dilation_sq (F : A) :
    dilation F ^ 2 = Matrix.fromBlocks (Fᴴ * F) 0 0 (F * Fᴴ) := by
  simp [dilation, pow_two, Matrix.fromBlocks_multiply]

def posThreshold (b x : ℝ) : ℝ := if b ≤ x then 1 else 0

def signedThreshold (b x : ℝ) : ℝ := posThreshold b x - posThreshold b (-x)

def inverseThreshold (b x : ℝ) : ℝ := if b ^ 2 ≤ x then (√x)⁻¹ else 0

theorem signed_eq_inverse (b x : ℝ) (hb : 0 < b) :
    signedThreshold b x = x * inverseThreshold b (x ^ 2) := by
  by_cases hx : b ≤ x
  · have hx' : 0 < x := hb.trans_le hx
    have hnx : ¬ b ≤ -x := by linarith
    have hs : b ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hb.le hx 2
    simp [signedThreshold, posThreshold, inverseThreshold, hx, hnx, hs, Real.sqrt_sq hx'.le,
      mul_inv_cancel₀ hx'.ne']
  · by_cases hnx : b ≤ -x
    · have hx' : x < 0 := by linarith
      have hs' : b ^ 2 ≤ (-x) ^ 2 := pow_le_pow_left₀ hb.le hnx 2
      have hs : b ^ 2 ≤ x ^ 2 := by simpa using hs'
      simp only [signedThreshold, posThreshold, ite_eq_right hx, ite_eq_left hnx, zero_sub,
        inverseThreshold, ite_eq_left hs, Real.sqrt_sq_eq_abs, abs_of_neg hx']
      field_simp [hx'.ne]
    · have hs : ¬ b ^ 2 ≤ x ^ 2 := by
        have ha : |x| < b := abs_lt.mpr ⟨by linarith [lt_of_not_ge hnx], lt_of_not_ge hx⟩
        have hh := pow_lt_pow_left₀ ha (abs_nonneg x) (by norm_num : (2 : ℕ) ≠ 0)
        simpa using not_le.mpr hh
      simp [signedThreshold, posThreshold, inverseThreshold, hx, hnx, hs]

theorem signed_sq (b x : ℝ) (hb : 0 < b) :
    signedThreshold b x * signedThreshold b x = posThreshold (b ^ 2) (x ^ 2) := by
  by_cases hx : b ≤ x
  · have hnx : ¬b ≤ -x := by linarith
    have hs : b ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hb.le hx 2
    simp [signedThreshold, posThreshold, hx, hnx, hs]
  · by_cases hnx : b ≤ -x
    · have hs' : b ^ 2 ≤ (-x) ^ 2 := pow_le_pow_left₀ hb.le hnx 2
      have hs : b ^ 2 ≤ x ^ 2 := by simpa using hs'
      simp [signedThreshold, posThreshold, hx, hnx, hs]
    · have hs : ¬ b ^ 2 ≤ x ^ 2 := by
        have ha : |x| < b := abs_lt.mpr ⟨by linarith [lt_of_not_ge hnx], lt_of_not_ge hx⟩
        have hh := pow_lt_pow_left₀ ha (abs_nonneg x) (by norm_num : (2 : ℕ) ≠ 0)
        simpa using not_le.mpr hh
      simp [signedThreshold, posThreshold, hx, hnx, hs]

theorem spectralCut_cfc {n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : X.IsHermitian) (b : ℝ) :
    spectralCut hX b = cfc (posThreshold b) X := by
  rw [hX.cfc_eq]
  unfold spectralCut Matrix.IsHermitian.cfc
  apply congrArg (basis hX.eigenvectorUnitary)
  ext i j
  by_cases hij : i = j
  · subst j
    simp [BaseSpectralCutEstimate.cut, BaseSpectralLayer.bit, ALTSpectralCoarea.cut,
      posThreshold, BaseSchmidtMismatch.weight]
  · simp [BaseSpectralCutEstimate.cut, BaseSchmidtMismatch.weight, Matrix.diagonal_apply_ne, hij]

theorem signed_cut_cfc {n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : X.IsHermitian) (b : ℝ) :
    spectralCut hX b - spectralCut hX.neg b = cfc (signedThreshold b) X := by
  rw [spectralCut_cfc, spectralCut_cfc]
  unfold signedThreshold
  rw [cfc_sub (posThreshold b) (fun x => posThreshold b (-x)) X
    (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _)]
  congr 1
  exact (cfc_comp_neg (posThreshold b) X
    ((X.finite_real_spectrum.image (fun x : ℝ => -x)).continuousOn _) hX).symm

def rectCut (F : A) (b : ℝ) : A := F * cfc (inverseThreshold b) (Fᴴ * F)

theorem signed_dilation (F : A) (b : ℝ) (hb : 0 < b) :
    cfc (signedThreshold b) (dilation F) = dilation (rectCut F b) := by
  let D := dilation F
  have hD : D.IsHermitian := dilation_hermitian F
  have hX := (Matrix.posSemidef_conjTranspose_mul_self F).isHermitian
  have hY := (Matrix.posSemidef_self_mul_conjTranspose F).isHermitian
  have hF : cfc (signedThreshold b) D =
      D * cfc (inverseThreshold b) (D ^ 2) := by
    have hfun : signedThreshold b = fun x => x * inverseThreshold b (x ^ 2) :=
      funext fun x => signed_eq_inverse b x hb
    rw [hfun]
    change cfc (fun x => id x * inverseThreshold b (x ^ 2)) D = _
    rw [cfc_mul id (fun x => inverseThreshold b (x ^ 2)) D
        (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)]
    exact congrArg₂ (fun X Y : BigMat => X * Y) (cfc_id ℝ D hD)
      (cfc_comp_pow (inverseThreshold b) 2 D
        ((D.finite_real_spectrum.image (fun x => x ^ 2)).continuousOn _) hD)
  rw [hF]
  change dilation F * cfc (inverseThreshold b) (dilation F ^ 2) = _
  rw [dilation_sq, cfc_blockDiag _ _ hX hY]
  simp only [dilation, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, rectCut]
  have hSelf : (cfc (signedThreshold b) D : BigMat).IsHermitian := cfc_predicate _ _
  have hh := hSelf.eq
  rw [hF] at hh
  change (dilation F * cfc (inverseThreshold b) (dilation F ^ 2))ᴴ =
    dilation F * cfc (inverseThreshold b) (dilation F ^ 2) at hh
  rw [dilation_sq, cfc_blockDiag _ _ hX hY] at hh
  simp only [dilation, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero] at hh
  have he := congrArg Matrix.toBlocks₁₂ hh
  simp only [Matrix.toBlocks_fromBlocks₁₂] at he
  rw [he]

omit [DecidableEq k] in
theorem rectCut_source (F : A) (b : ℝ) (hb : 0 < b) :
    (rectCut F b)ᴴ * rectCut F b =
      spectralCut (Matrix.posSemidef_conjTranspose_mul_self F).isHermitian (b ^ 2) := by
  classical
  let D := dilation F
  have hD : D.IsHermitian := dilation_hermitian F
  have hX := (Matrix.posSemidef_conjTranspose_mul_self F).isHermitian
  have hY := (Matrix.posSemidef_self_mul_conjTranspose F).isHermitian
  have hFun : (fun x => signedThreshold b x * signedThreshold b x) =
      fun x => posThreshold (b ^ 2) (x ^ 2) := funext fun x => signed_sq b x hb
  have h : cfc (signedThreshold b) D * cfc (signedThreshold b) D =
      cfc (posThreshold (b ^ 2)) (D ^ 2) := by
    rw [← cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _)
      (D.finite_real_spectrum.continuousOn _),
      hFun]
    exact cfc_comp_pow (posThreshold (b ^ 2)) 2 D
      ((D.finite_real_spectrum.image (fun x => x ^ 2)).continuousOn _) hD
  change cfc (signedThreshold b) (dilation F) * cfc (signedThreshold b) (dilation F) =
      cfc (posThreshold (b ^ 2)) (dilation F ^ 2) at h
  rw [signed_dilation F b hb, ← pow_two, dilation_sq, dilation_sq,
    cfc_blockDiag _ _ hX hY] at h
  simpa only [Matrix.toBlocks_fromBlocks₁₁, ← spectralCut_cfc _ hX] using
    congrArg Matrix.toBlocks₁₁ h

end Papers.LowTotalDegree.BCSHalting.ALTDilationFunctional
