module

public import Papers.LowTotalDegree.BCSHalting.ALTStretchTrace
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
import Mathlib.Tactic

/-! Matrix exponentiation along an orthogonal finite partition and definitive
invertibility of the supported Gram matrix under every such stretch. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPartitionStretch

open Matrix ALTStretchProjection ALTStretchTrace ALTResolventDerivative
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ALTResolventDerivative

variable {n j : Type} [Fintype n] [DecidableEq n] [Fintype j]

local notation "Mat" => Matrix n n ℂ

structure Partition (E : j → Mat) : Prop where
  hermitian : ∀ i, (E i)ᴴ = E i
  idem : ∀ i, E i * E i = E i
  orthogonal : ∀ i l, i ≠ l → E i * E l = 0
  complete : (∑ i, E i) = 1

def weighted (E : j → Mat) (a : j → ℝ) : Mat := ∑ i, a i • E i

theorem weighted_one (E : j → Mat) (hE : Partition E) :
    weighted E (fun _ => 1) = 1 := by
  simpa only [weighted, one_smul] using hE.complete

theorem weighted_mul (E : j → Mat) (hE : Partition E) (a b : j → ℝ) :
    weighted E a * weighted E b = weighted E (fun i => a i * b i) := by
  classical
  unfold weighted
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, hE.idem]
  · intro l _ hl
    rw [smul_mul_smul_comm, hE.orthogonal i l hl.symm, smul_zero]
  · simp

def blockExp (t : ℝ) (E : j → Mat) (a : j → ℝ) : Mat :=
  weighted E (fun i => Real.exp (t * a i))

theorem blockExp_mul (t : ℝ) (E : j → Mat) (hE : Partition E) (a b : j → ℝ) :
    blockExp t E a * blockExp t E b = blockExp t E (fun i => a i + b i) := by
  rw [blockExp, blockExp, weighted_mul E hE, blockExp]
  congr 1
  funext i
  rw [mul_add, Real.exp_add]

theorem blockExp_unit (t : ℝ) (E : j → Mat) (hE : Partition E) (a : j → ℝ) :
    IsUnit (blockExp t E a) := by
  let b (i : j) := -a i
  have h1 : blockExp t E a * blockExp t E b = 1 := by
    rw [blockExp_mul t E hE, blockExp]
    simp only [b, add_neg_cancel, mul_zero, Real.exp_zero, weighted_one E hE]
  have h2 : blockExp t E b * blockExp t E a = 1 := by
    rw [blockExp_mul t E hE, blockExp]
    simp only [b, neg_add_cancel, mul_zero, Real.exp_zero, weighted_one E hE]
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

def blockStretch (t : ℝ) (E : j → Mat) (Y : Mat) (a : j → ℝ) : Mat := blockExp t E a * Y

omit [DecidableEq n] in
theorem dot_gram (Z : Mat) (x : n → ℂ) :
    star x ⬝ᵥ ((Zᴴ * Z) *ᵥ x) = star (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

theorem gram_stretched_posDef (P Y W : Mat) (hP : Yᴴ * Y = P) (hP₂ : P * P = P)
    (hW : IsUnit W) : (gram P (W * Y)).PosDef := by
  let Z := W * Y
  let C := 1 - P
  have hH : Pᴴ = P := (hP ▸ Matrix.posSemidef_conjTranspose_mul_self Y).isHermitian.eq
  have hCpr := ALTProjectionThreshold.complement_projection P hH hP₂
  have hC : Cᴴ * C = C := by
    change (1 - P)ᴴ * (1 - P) = 1 - P
    rw [hCpr.1, hCpr.2]
  have hCp : C.PosSemidef := ALTProjectionThreshold.projection_pos C hCpr.1 hCpr.2
  have hGr : (gram P Z).PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self Z).add hCp
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hGr.isHermitian
  intro x hx
  have he : star x ⬝ᵥ (gram P Z *ᵥ x) =
      star (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) + star (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    change star x ⬝ᵥ ((Zᴴ * Z + C) *ᵥ x) = _
    rw [Matrix.add_mulVec, dotProduct_add, dot_gram]
    congr 1
    conv_lhs => rw [← hC, dot_gram]
  rw [he]
  by_cases hy : Y *ᵥ x = 0
  · have hPx : P *ᵥ x = 0 := by rw [← hP, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
    have hCx : C *ᵥ x = x := by
      change (1 - P) *ᵥ x = x
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPx, sub_zero]
    rw [hCx]
    exact add_pos_of_nonneg_of_pos (dotProduct_star_self_nonneg _)
      (dotProduct_star_self_pos_iff.mpr hx)
  · have hWi := Matrix.mulVec_injective_iff_isUnit.mpr hW
    have hZx : Z *ᵥ x ≠ 0 := by
      change (W * Y) *ᵥ x ≠ 0
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_zero W, hWi.ne_iff]
      exact hy
    exact add_pos_of_pos_of_nonneg (dotProduct_star_self_pos_iff.mpr hZx)
      (dotProduct_star_self_nonneg _)

theorem blockGram_unit (t : ℝ) (E : j → Mat) (hE : Partition E) (P Y : Mat)
    (hP : Yᴴ * Y = P) (hP₂ : P * P = P) (a : j → ℝ) :
    IsUnit (gram P (blockStretch t E Y a)) :=
  (gram_stretched_posDef P Y _ hP hP₂ (blockExp_unit t E hE a)).isUnit

omit [DecidableEq n] in
theorem mulVec_source_projection (P Y : Mat) (hP : Yᴴ * Y = P) (hP₂ : P * P = P) :
    Y * P = Y := by
  classical
  let C : Mat := 1 - P
  have hH : Pᴴ = P := (hP ▸ Matrix.posSemidef_conjTranspose_mul_self Y).isHermitian.eq
  have hCpr := ALTProjectionThreshold.complement_projection P hH hP₂
  have h : (Y * C)ᴴ * (Y * C) = 0 := by
    rw [Matrix.conjTranspose_mul, show Cᴴ = C from hCpr.1]
    calc
      _ = C * (Yᴴ * Y) * C := by noncomm_ring
      _ = _ := by
        rw [hP]
        change (1 - P) * P * C = 0
        rw [Matrix.sub_mul, Matrix.one_mul, hP₂, sub_self, Matrix.zero_mul]
  have hz := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [h, Matrix.trace_zero])
  change Y * C = 0 at hz
  change Y * (1 - P) = 0 at hz
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
  exact hz.symm

end Papers.LowTotalDegree.BCSHalting.ALTPartitionStretch
