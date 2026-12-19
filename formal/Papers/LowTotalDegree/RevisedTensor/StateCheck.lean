module

public import Papers.LowTotalDegree.RevisedTensor.BlockContraction
public import Papers.LowTotalDegree.RevisedTensor.RootChange
import Mathlib.Tactic

/-! The state-preserving check in (M5). -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N A : Type*} [Fintype N] [Fintype A] [DecidableEq N]

/-- The one-point Kraus channel applied to the state square. -/
noncomputable def checkChannel (K : A → Matrix N N ℂ) (ρ : Matrix N N ℂ) :=
  ∑ a, K a * ρ * K a

/-- Common upper envelope using the positive part of the excess. -/
noncomputable def checkEnvelope (K : A → Matrix N N ℂ) (ρ : Matrix N N ℂ) :=
  ρ + (checkChannel K ρ - ρ)⁺

omit [DecidableEq N] in
theorem checkChannel_psd (K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    {ρ : Matrix N N ℂ} (hρ : ρ.PosSemidef) : (checkChannel K ρ).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun a _ => by
    simpa only [(hK a).eq] using hρ.mul_mul_conjTranspose_same (K a)

theorem checkEnvelope_posDef (K : A → Matrix N N ℂ) {ρ : Matrix N N ℂ}
    (hρ : ρ.PosDef) : (checkEnvelope K ρ).PosDef :=
  hρ.add_posSemidef (CFC.posPart_nonneg _).posSemidef

theorem checkEnvelope_state (K : A → Matrix N N ℂ) (ρ : Matrix N N ℂ) :
    (checkEnvelope K ρ - ρ).PosSemidef := by
  rw [checkEnvelope, add_sub_cancel_left]
  exact (CFC.posPart_nonneg _).posSemidef

theorem checkEnvelope_channel (K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    {ρ : Matrix N N ℂ} (hρ : ρ.PosSemidef) :
    (checkEnvelope K ρ - checkChannel K ρ).PosSemidef := by
  have h := CFC.le_posPart (a := checkChannel K ρ - ρ)
    ((checkChannel_psd K hK hρ).isHermitian.sub hρ.isHermitian)
  have hs := Matrix.le_iff.mp h
  convert hs using 1
  unfold checkEnvelope
  abel

omit [Fintype A] in
/-- The positive square root of a positive-definite matrix is invertible. -/
theorem sqrt_det_unit_of_posDef {H : Matrix N N ℂ} (hH : H.PosDef) :
    IsUnit (CFC.sqrt H).det := by
  have hs := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hu : IsUnit H := hH.isUnit
  rw [← hs, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

omit [Fintype A] in
/-- Conjugation by the inverse square root normalizes the envelope. -/
theorem inverse_root_sandwich {H : Matrix N N ℂ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * H * (CFC.sqrt H)⁻¹ = 1 := by
  let R := CFC.sqrt H
  have hR : IsUnit R.det := sqrt_det_unit_of_posDef hH
  change R⁻¹ * H * R⁻¹ = 1
  rw [← CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  change R⁻¹ * (R * R) * R⁻¹ = 1
  rw [← Matrix.mul_assoc R⁻¹ R R, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hR]

omit [Fintype A] in
/-- Any matrix dominated by the envelope has a normalized compression bounded by identity. -/
theorem inverse_root_cap {H Y : Matrix N N ℂ} (hH : H.PosDef) (hY : (H - Y).PosSemidef) :
    (1 - (CFC.sqrt H)⁻¹ * Y * (CFC.sqrt H)⁻¹).PosSemidef := by
  let R := (CFC.sqrt H)⁻¹
  have hR : R.IsHermitian := (CFC.sqrt_nonneg H).posSemidef.inv.isHermitian
  have hu := hY.conjTranspose_mul_mul_same R
  rw [hR.eq, Matrix.mul_sub, Matrix.sub_mul, inverse_root_sandwich hH] at hu
  exact hu

/-- The actual state-preserving Kraus factors, with `ρ = X²`. -/
noncomputable def stateCheckFactor (K : A → Matrix N N ℂ) (X : Matrix N N ℂ) (a : A) :=
  X * K a * (CFC.sqrt (checkEnvelope K (X * X)))⁻¹

theorem stateCheckFactor_gram_cap (K : A → Matrix N N ℂ)
    (hK : ∀ a, (K a).IsHermitian) {X : Matrix N N ℂ} (hX : X.PosDef) :
    (1 - ∑ a, (stateCheckFactor K X a)ᴴ * stateCheckFactor K X a).PosSemidef := by
  let H := checkEnvelope K (X * X)
  let R := (CFC.sqrt H)⁻¹
  have hρ : (X * X).PosDef := by
    simpa only [hX.isHermitian.eq] using Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hR : R.IsHermitian := (CFC.sqrt_nonneg H).posSemidef.inv.isHermitian
  have he (a : A) : (stateCheckFactor K X a)ᴴ * stateCheckFactor K X a =
      R * (K a * (X * X) * K a) * R := by
    change (X * K a * R)ᴴ * (X * K a * R) = _
    simp only [Matrix.conjTranspose_mul, hR.eq, hX.isHermitian.eq, (hK a).eq, Matrix.mul_assoc]
  simp only [he, ← Matrix.sum_mul, ← Matrix.mul_sum]
  exact inverse_root_cap (checkEnvelope_posDef K hρ) (checkEnvelope_channel K hK hρ.posSemidef)

/-- Individual state sandwich is dominated by the corresponding effect. -/
theorem stateCheckFactor_effect_cap (K : A → Matrix N N ℂ)
    (hK : ∀ a, (K a).IsHermitian) {X : Matrix N N ℂ} (hX : X.PosDef) (a : A) :
    (X * (K a * K a) * X -
      stateCheckFactor K X a * (X * X) * (stateCheckFactor K X a)ᴴ).PosSemidef := by
  let H := checkEnvelope K (X * X)
  let R := (CFC.sqrt H)⁻¹
  have hρ : (X * X).PosDef := by
    simpa only [hX.isHermitian.eq] using Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hR : R.IsHermitian := (CFC.sqrt_nonneg H).posSemidef.inv.isHermitian
  have hcap := inverse_root_cap (checkEnvelope_posDef K hρ) (checkEnvelope_state K (X * X))
  have h := hcap.mul_mul_conjTranspose_same (X * K a)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.conjTranspose_mul, (hK a).eq, hX.isHermitian.eq] at h
  change (X * (K a * K a) * X - (X * K a * R) * (X * X) * (X * K a * R)ᴴ).PosSemidef
  simpa only [Matrix.conjTranspose_mul, (hK a).eq, hX.isHermitian.eq, hR.eq, Matrix.mul_assoc]
    using h

/-- An individual Gram contribution is bounded by the whole Gram cap. -/
theorem stateCheckFactor_contraction (K : A → Matrix N N ℂ)
    (hK : ∀ a, (K a).IsHermitian) {X : Matrix N N ℂ} (hX : X.PosDef) (a : A) :
    (1 - (stateCheckFactor K X a)ᴴ * stateCheckFactor K X a).PosSemidef := by
  classical
  let L := stateCheckFactor K X
  have hs : (∑ b ∈ univ.erase a, (L b)ᴴ * L b).PosSemidef :=
    Matrix.posSemidef_sum _ fun b _ => Matrix.posSemidef_conjTranspose_mul_self (L b)
  have he := sum_erase_add univ (fun b => (L b)ᴴ * L b) (mem_univ a)
  have h := (stateCheckFactor_gram_cap K hK hX).add hs
  change (1 - (L a)ᴴ * L a).PosSemidef
  convert h using 1
  rw [← he]
  abel

/-- Removing the inner contraction leaves a sandwich of the old marginal. -/
theorem sandwich_list_cap {I : Type*} [Fintype I] (W : I → Matrix N N ℂ)
    (L ρ : Matrix N N ℂ) (hL : (1 - Lᴴ * L).PosSemidef)
    (hW : (ρ - ∑ i, W i * (W i)ᴴ).PosSemidef) :
    (L * ρ * Lᴴ - ∑ i, (L * W i * Lᴴ) * (L * W i * Lᴴ)ᴴ).PosSemidef := by
  have h₁ := hW.mul_mul_conjTranspose_same L
  have h₂ (i : I) : (L * W i * (W i)ᴴ * Lᴴ -
      (L * W i * Lᴴ) * (L * W i * Lᴴ)ᴴ).PosSemidef := by
    have h := hL.mul_mul_conjTranspose_same (L * W i)
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
  have h := h₁.add (Matrix.posSemidef_sum univ fun i _ => h₂ i)
  convert h using 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
    Finset.sum_sub_distrib, Matrix.mul_assoc]
  abel

/-- Pointwise preservation of the left marginal for the ordered Kraus sandwich. -/
theorem stateCheck_left_marginal {I : Type*} [Fintype I] (K : A → Matrix N N ℂ)
    (hK : ∀ a, (K a).IsHermitian) (hc : ∑ a, K a * K a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef) (W : I → Matrix N N ℂ)
    (hW : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef) :
    (X * X - ∑ a, ∑ i, (stateCheckFactor K X a * W i * (stateCheckFactor K X a)ᴴ) *
      (stateCheckFactor K X a * W i * (stateCheckFactor K X a)ᴴ)ᴴ).PosSemidef := by
  let L := stateCheckFactor K X
  have h (a : A) : (X * (K a * K a) * X -
      ∑ i, (L a * W i * (L a)ᴴ) * (L a * W i * (L a)ᴴ)ᴴ).PosSemidef := by
    have ha := (stateCheckFactor_effect_cap K hK hX a).add
      (sandwich_list_cap W (L a) (X * X) (stateCheckFactor_contraction K hK hX a) hW)
    convert ha using 1
    dsimp only [L]
    abel
  have h₁ := Matrix.posSemidef_sum univ fun a _ => h a
  rw [Finset.sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, hc, Matrix.mul_one] at h₁
  exact h₁

/-- Reflection gives the right marginal without assuming Hermitian list entries. -/
theorem stateCheck_right_marginal {I : Type*} [Fintype I] (K : A → Matrix N N ℂ)
    (hK : ∀ a, (K a).IsHermitian) (hc : ∑ a, K a * K a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef) (W : I → Matrix N N ℂ)
    (hW : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    (X * X - ∑ a, ∑ i, (stateCheckFactor K X a * W i * (stateCheckFactor K X a)ᴴ)ᴴ *
      (stateCheckFactor K X a * W i * (stateCheckFactor K X a)ᴴ)).PosSemidef := by
  have he (a : A) (i : I) : stateCheckFactor K X a * (W i)ᴴ * (stateCheckFactor K X a)ᴴ =
      (stateCheckFactor K X a * W i * (stateCheckFactor K X a)ᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h := stateCheck_left_marginal K hK hc hX (fun i => (W i)ᴴ)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hW)
  simpa only [he, Matrix.conjTranspose_conjTranspose] using h

/-- Separate the error due to the modified root from the original commutator. -/
theorem stateCheck_error_split (K : A → Matrix N N ℂ)
    {X : Matrix N N ℂ} (hX : X.PosDef) (a : A) :
    (stateCheckFactor K X a - K a) * X =
      stateCheckFactor K X a * (X - CFC.sqrt (checkEnvelope K (X * X))) +
        (X * K a - K a * X) := by
  let H := checkEnvelope K (X * X)
  let R := CFC.sqrt H
  have hρ : (X * X).PosDef := by
    simpa only [hX.isHermitian.eq] using Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hi : IsUnit R.det := sqrt_det_unit_of_posDef (checkEnvelope_posDef K hρ)
  have he : stateCheckFactor K X a * R = X * K a := by
    change X * K a * R⁻¹ * R = _
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hi, Matrix.mul_one]
  change _ = stateCheckFactor K X a * (X - R) + _
  rw [Matrix.sub_mul, Matrix.mul_sub, he]
  abel

/-- The state-root part of the error has squared norm at most the trace
increase of the common envelope. -/
theorem stateCheck_root_budget (K : A → Matrix N N ℂ)
    (hK : ∀ a, (K a).IsHermitian) {X : Matrix N N ℂ} (hX : X.PosDef) :
    (∑ a, rectSquare (stateCheckFactor K X a *
      (X - CFC.sqrt (checkEnvelope K (X * X))))) ≤ (checkEnvelope K (X * X) - X * X).trace.re := by
  let H := checkEnvelope K (X * X)
  let R := CFC.sqrt H
  have hρ : (X * X).PosDef := by
    simpa only [hX.isHermitian.eq] using Matrix.PosDef.conjTranspose_mul_self X hX.mulVec_injective
  have hH := checkEnvelope_posDef K hρ
  have hc := capped_left_gram (X - R) (stateCheckFactor K X) 1
    (by simpa only [Complex.ofReal_one, one_smul] using stateCheckFactor_gram_cap K hK hX)
  rw [one_mul] at hc
  refine hc.trans ?_
  have hsq : R * R = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hs : (R * R - X * X).PosSemidef := by
    rw [hsq]
    exact checkEnvelope_state K (X * X)
  have ht := root_change_trace hX.posSemidef (CFC.sqrt_nonneg H).posSemidef hs
  rw [hsq] at ht
  rw [← neg_sub R X, rectSquare_neg]
  exact ht

/-- Aggregate the two terms of the state-adjustment error, before estimating
the envelope trace by the original commutator cost. -/
theorem stateCheck_factor_change {Q : Type*} [Fintype Q]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (K : Q → A → Matrix N N ℂ)
    (hK : ∀ x a, (K x a).IsHermitian) {X : Matrix N N ℂ} (hX : X.PosDef) :
    √(∑ x, p x * ∑ a, rectSquare ((stateCheckFactor (K x) X a - K x a) * X)) ≤
      √(∑ x, p x * (checkEnvelope (K x) (X * X) - X * X).trace.re) +
      √(∑ x, p x * ∑ a, rectSquare (K x a * X - X * K x a)) := by
  let F (x : Q) (a : A) :=
    stateCheckFactor (K x) X a * (X - CFC.sqrt (checkEnvelope (K x) (X * X)))
  let G (x : Q) (a : A) := X * K x a - K x a * X
  have h := rectSquare_weighted_triangle p hp F G
  have hF : (∑ x, p x * ∑ a, rectSquare (F x a)) ≤
      ∑ x, p x * (checkEnvelope (K x) (X * X) - X * X).trace.re :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (stateCheck_root_budget (K x) (hK x) hX)
      (hp x)
  have hG (x : Q) (a : A) : rectSquare (G x a) = rectSquare (K x a * X - X * K x a) := by
    dsimp only [G]
    rw [← neg_sub, rectSquare_neg]
  have he (x : Q) (a : A) : F x a + G x a = (stateCheckFactor (K x) X a - K x a) * X :=
    (stateCheck_error_split (K x) hX a).symm
  simp only [he, hG] at h
  exact h.trans (add_le_add_left (Real.sqrt_le_sqrt hF) _)

end Papers.LowTotalDegree.RevisedTensor
