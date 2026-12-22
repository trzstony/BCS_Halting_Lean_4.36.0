module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.LowTotalDegree.Pauli
import Mathlib.Tactic

/-!
# The pointwise inequality in the Laplace proof of Lemma 2.2

Source: revised `label-free-final.tex`, Lemma 2.2 (`lem:frac`), the display defining `R(u)`.

For a Hermitian matrix `X` and a positive linear map `Λ` on `M_n(ℂ)` that is self-adjoint for
the Hilbert–Schmidt inner product,
`Re tr(X Λ(X)) − Re tr((2X − X² − ½ I) Λ(I)) = ½ ∑_{ij} w_{ij} (x_i + x_j − 1)² ≥ 0`,
where `x_i` are the eigenvalues of `X` and `w_{ij} = tr(P_i Λ(P_j)) ≥ 0` for the spectral
projections `P_i`. Only positivity (not complete positivity) is used, as the source remarks.

## Main results

* `IsPositiveMap`, `IsHSSelfAdjoint` — the two hypotheses on `Λ`.
* `quad_nonneg` — the inequality above.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A linear map on matrices is positive if it maps positive semidefinite matrices to positive
semidefinite matrices. -/
def IsPositiveMap (Λ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ A : Matrix n n ℂ, A.PosSemidef → (Λ A).PosSemidef

/-- A linear map on matrices is self-adjoint for the Hilbert–Schmidt inner product
`⟨A, C⟩ = tr(Aᴴ C)`. -/
def IsHSSelfAdjoint (Λ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ A C : Matrix n n ℂ, (Aᴴ * Λ C).trace = ((Λ A)ᴴ * C).trace

/-- Spectral projections `P_i = U E_{ii} Uᴴ` of a unitary change of basis. -/
noncomputable def specProj (U : Matrix n n ℂ) (i : n) : Matrix n n ℂ :=
  U * Matrix.single i i 1 * Uᴴ

section Proj

variable {U : Matrix n n ℂ} (hU : Uᴴ * U = 1)
include hU

lemma specProj_mul (i j : n) :
    specProj U i * specProj U j = if i = j then specProj U i else 0 := by
  unfold specProj
  have : U * Matrix.single i i (1 : ℂ) * Uᴴ * (U * Matrix.single j j 1 * Uᴴ) =
      U * (Matrix.single i i 1 * Matrix.single j j 1) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [this]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Matrix.single_mul_single_of_ne]

omit hU in
lemma specProj_conjTranspose (i : n) : (specProj U i)ᴴ = specProj U i := by
  unfold specProj
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma specProj_eq_conjTranspose_mul_self (i : n) :
    specProj U i = (specProj U i)ᴴ * specProj U i := by
  rw [specProj_conjTranspose, specProj_mul hU]; simp

omit hU in
lemma sum_smul_specProj (a : n → ℂ) :
    U * Matrix.diagonal a * Uᴴ = ∑ i, a i • specProj U i := by
  unfold specProj
  have hd : Matrix.diagonal a = ∑ i, Matrix.single i i (a i) := by
    ext p q
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have h0 : ∀ c : n, (if c = p ∧ c = q then a c else 0) = 0 := fun c =>
        ite_eq_right_iff.mpr fun h => absurd (h.1.symm.trans h.2) hpq
      simp [hpq, h0]
  rw [hd]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Matrix.single i i (a i) = a i • Matrix.single i i (1 : ℂ) by simp,
    Matrix.mul_smul, Matrix.smul_mul]

lemma specProj_mul_sum (a b : n → ℂ) :
    (∑ i, a i • specProj U i) * (∑ j, b j • specProj U j) = ∑ i, (a i * b i) • specProj U i := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    specProj_mul hU, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji; simp [hji]
  · simp

end Proj

/-- **The pointwise inequality `R ≥ 0`.** For Hermitian `X`, positive and Hilbert–Schmidt
self-adjoint `Λ`:
`Re tr((2X − X² − ½ I) Λ(I)) ≤ Re tr(X Λ(X))`. -/
theorem quad_nonneg {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {Λ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hpos : IsPositiveMap Λ) (hsa : IsHSSelfAdjoint Λ) :
    (((2 : ℂ) • X - X * X - (1 / 2 : ℂ) • 1) * Λ 1).trace.re ≤ (X * Λ X).trace.re := by
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
    simpa [hUdef, Matrix.star_eq_conjTranspose] using this
  have hUU : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.2
    simpa [hUdef, Matrix.star_eq_conjTranspose] using this
  set x : n → ℝ := hX.eigenvalues
  have hPPc : ∀ i, (specProj U i)ᴴ * specProj U i = specProj U i :=
    fun i => (specProj_eq_conjTranspose_mul_self hU i).symm
  have hPpsd : ∀ i, (specProj U i).PosSemidef := fun i => by
    rw [specProj_eq_conjTranspose_mul_self hU i]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hPh : ∀ i, (specProj U i)ᴴ = specProj U i := fun i => specProj_conjTranspose i
  set P := specProj U with hPdef
  -- `X = ∑ xᵢ Pᵢ`, `I = ∑ Pᵢ`
  have hXsum : X = ∑ i, (x i : ℂ) • P i := by
    have h := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [← sum_smul_specProj (U := U)]
    exact h
  have hone : (1 : Matrix n n ℂ) = ∑ i, (1 : ℂ) • P i := by
    rw [← sum_smul_specProj (U := U), Matrix.diagonal_one, Matrix.mul_one, hUU]
  set F : (n → ℂ) → Matrix n n ℂ := fun a => ∑ i, a i • P i
  have hmul : ∀ a b, F a * F b = F (fun i => a i * b i) := fun a b => specProj_mul_sum hU a b
  -- the polynomial `2X − X² − ½ I` in the spectral basis
  have hpoly : (2 : ℂ) • X - X * X - (1 / 2 : ℂ) • 1 =
      F (fun i => 2 * (x i : ℂ) - (x i : ℂ) * (x i : ℂ) - 1 / 2) := by
    rw [hXsum, hmul (fun i => (x i : ℂ)) (fun i => (x i : ℂ))]
    conv_lhs => rw [hone]
    simp only [F, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ring
  -- weights
  set w : n → n → ℝ := fun i j => (P i * Λ (P j)).trace.re
  have hw : ∀ i j, 0 ≤ w i j := by
    intro i j
    have hΛ : (Λ (P j)).PosSemidef := hpos _ (hPpsd j)
    have := re_trace_mul_conjTranspose_mul_nonneg hΛ (P i)
    rw [hPPc i, Matrix.trace_mul_comm] at this
    exact this
  have hsym : ∀ i j, w i j = w j i := by
    intro i j
    simp only [w]
    have h := hsa (P i) (P j)
    rw [hPh i] at h
    have hΛh : (Λ (P i))ᴴ = Λ (P i) := (hpos _ (hPpsd i)).isHermitian.eq
    rw [hΛh, Matrix.trace_mul_comm (Λ (P i))] at h
    rw [h]
  -- bilinear expansion
  have hexp : ∀ a b : n → ℝ, (F (fun i => (a i : ℂ)) * Λ (F (fun j => (b j : ℂ)))).trace.re =
      ∑ i, ∑ j, a i * b j * w i j := by
    intro a b
    simp only [F, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, w]
    ring
  have hL : (X * Λ X).trace.re = ∑ i, ∑ j, x i * x j * w i j := by
    rw [hXsum]; exact hexp x x
  have hR : (((2 : ℂ) • X - X * X - (1 / 2 : ℂ) • 1) * Λ 1).trace.re =
      ∑ i, ∑ j, (2 * x i - x i ^ 2 - 1 / 2) * 1 * w i j := by
    rw [hpoly]
    have h1 : (1 : Matrix n n ℂ) = F (fun j => ((1 : ℝ) : ℂ)) := by
      rw [hone]; simp [F]
    have hc : (fun i => 2 * (x i : ℂ) - (x i : ℂ) * (x i : ℂ) - 1 / 2) =
        fun i => ((2 * x i - x i ^ 2 - 1 / 2 : ℝ) : ℂ) := by
      funext i; push_cast; ring
    rw [h1, hc]
    exact hexp _ _
  rw [hL, hR]
  -- `∑ w (x_i + x_j − 1)² / 2 ≥ 0` and symmetrization of `∑ w x_j²`
  have hswap : ∑ i, ∑ j, x j ^ 2 * w i j = ∑ i, ∑ j, x i ^ 2 * w i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym]
  have hswap1 : ∑ i, ∑ j, x j * w i j = ∑ i, ∑ j, x i * w i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym]
  have hsq : 0 ≤ ∑ i, ∑ j, (x i + x j - 1) ^ 2 * w i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (hw i j)
  have hident : ∑ i, ∑ j, (x i + x j - 1) ^ 2 * w i j =
      2 * (∑ i, ∑ j, x i * x j * w i j) - 2 * ∑ i, ∑ j, (2 * x i - x i ^ 2 - 1 / 2) * 1 * w i j
        + (∑ i, ∑ j, x j ^ 2 * w i j - ∑ i, ∑ j, x i ^ 2 * w i j)
        - 2 * (∑ i, ∑ j, x j * w i j - ∑ i, ∑ j, x i * w i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hswap, hswap1, sub_self, sub_self, mul_zero, sub_zero, add_zero] at hident
  linarith

end Papers.LowTotalDegree
