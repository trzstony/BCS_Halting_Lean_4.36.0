module

public import Papers.LowTotalDegree.Comparison
import Mathlib.Tactic

/-! Hilbert–Schmidt trace identities underlying the reflected four-copy argument. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {I N : Type*} [Fintype I] [Fintype N]

noncomputable def hsSquare (B : Matrix N N ℂ) : ℝ := (Bᴴ * B).trace.re

/-- The Gram operator of the reflected pair list. -/
noncomputable def rightGram (V : I → Matrix N N ℂ) : Matrix N N ℂ :=
  ∑ i, (V i)ᴴ * V i

/-- Factoring the four-index sum across the middle (M16). Writing the reflected list as
the adjoints of the original pair list absorbs its index reversal by reindexing. -/
theorem reflected_hs_factor (V : I → Matrix N N ℂ) {K : Matrix N N ℂ}
    (hK : K.IsHermitian) :
    (∑ i, ∑ j, hsSquare (V i * K * (V j)ᴴ)) =
      (K * rightGram V * K * rightGram V).trace.re := by
  have hterm (i j : I) : hsSquare (V i * K * (V j)ᴴ) =
      (K * ((V i)ᴴ * V i) * K * ((V j)ᴴ * V j)).trace.re := by
    unfold hsSquare
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hK.eq]
    have he : V j * (K * (V i)ᴴ) * (V i * K * (V j)ᴴ) =
        V j * (K * ((V i)ᴴ * V i) * K * (V j)ᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [he, Matrix.trace_mul_comm (V j), Matrix.mul_assoc _ (V j)ᴴ (V j)]
  simp only [hterm, rightGram, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_comm

/-- Appending a list whose left marginal is bounded by the identity contracts the
squared Hilbert–Schmidt norm. In (M15) the list is (X^{-1}W_i). -/
theorem hs_append_le [DecidableEq N] (L : I → Matrix N N ℂ) (B : Matrix N N ℂ)
    (hL : (1 - ∑ i, L i * (L i)ᴴ).PosSemidef) :
    (∑ i, hsSquare (B * L i)) ≤ hsSquare B := by
  have he (i : I) : hsSquare (B * L i) =
      ((Bᴴ * B) * (L i * (L i)ᴴ)).trace.re := by
    unfold hsSquare
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm (L i)ᴴ]
    simp only [Matrix.mul_assoc]
  simp only [he, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
  have hp := Comparison.re_trace_mul_nonneg (Matrix.posSemidef_conjTranspose_mul_self B) hL
  simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
    sub_nonneg, hsSquare] using hp

/-- Cauchy–Schwarz against the normalized state in the weighted trace pairing.
Apply positivity to the centered Hermitian matrix after a square-root congruence. -/
theorem weighted_trace_sq_ge [DecidableEq N] {X B : Matrix N N ℂ}
    (hX : X.PosDef) (hB : B.IsHermitian) (hn : (X * X).trace.re = 1) :
    B.trace.re ^ 2 ≤ (X⁻¹ * B * X⁻¹ * B).trace.re := by
  let K := X⁻¹
  let G := CFC.sqrt K
  let b := B.trace.re
  let E := B - (b : ℂ) • (X * X)
  have hG : G * G = K := by
    simpa only [G, pow_two] using CFC.sq_sqrt K hX.posSemidef.inv.nonneg
  have hGh : G.IsHermitian := (CFC.sqrt_nonneg K).posSemidef.isHermitian
  have hdet := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hKE : K * E = K * B - (b : ℂ) • X := by
    simp only [E, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, K,
      Matrix.nonsing_inv_mul X hdet, Matrix.one_mul]
  have hE : E.IsHermitian := by
    change Eᴴ = E
    simp [E, Matrix.conjTranspose_mul, hB.eq, hX.isHermitian.eq]
  have hGE : (G * E * G).IsHermitian := by
    change (G * E * G)ᴴ = G * E * G
    simp only [Matrix.conjTranspose_mul, hE.eq, hGh.eq, Matrix.mul_assoc]
  have htr : ((G * E * G) * (G * E * G)).trace = ((K * E) * (K * E)).trace := by
    have he : (G * E * G) * (G * E * G) = G * (E * (G * G) * E * G) := by
      simp only [Matrix.mul_assoc]
    rw [he, Matrix.trace_mul_comm G, show (E * (G * G) * E * G) * G =
      E * (G * G) * E * (G * G) by simp only [Matrix.mul_assoc], hG]
    rw [Matrix.trace_mul_comm (E * K * E) K]
    simp only [Matrix.mul_assoc]
  have hp : 0 ≤ ((K * E) * (K * E)).trace.re := by
    rw [← htr]
    have hpos := (Matrix.posSemidef_conjTranspose_mul_self (G * E * G)).trace_nonneg
    rw [hGE.eq] at hpos
    exact (Complex.nonneg_iff.mp hpos).1
  have hc₁ : (K * B * X).trace.re = b := by
    rw [Matrix.trace_mul_comm (K * B) X, ← Matrix.mul_assoc,
      show X * K = 1 from Matrix.mul_nonsing_inv X hdet, Matrix.one_mul]
  have hc₂ : (X * (K * B)).trace.re = b := by
    rw [← Matrix.mul_assoc, show X * K = 1 from Matrix.mul_nonsing_inv X hdet,
      Matrix.one_mul]
  rw [hKE] at hp
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hc₁, hc₂, hn] at hp
  change b ^ 2 ≤ (K * B * K * B).trace.re
  rw [show K * B * K * B = (K * B) * (K * B) by simp only [Matrix.mul_assoc]]
  nlinarith

/-- The fourth-power lower bound once the half-weighted reflected list has been
identified. The trace pairing and its Cauchy–Schwarz step are fully discharged. -/
theorem reflected_hs_lower [DecidableEq N] (V : I → Matrix N N ℂ)
    {X : Matrix N N ℂ} (hX : X.PosDef) (hn : (X * X).trace.re = 1)
    (q : ℝ) (hq : (∑ i, hsSquare (V i)) = q / 2) :
    q ^ 2 / 4 ≤ ∑ i, ∑ j, hsSquare (V i * X⁻¹ * (V j)ᴴ) := by
  have hB : (rightGram V).IsHermitian := by
    change (rightGram V)ᴴ = rightGram V
    simp [rightGram, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
  have htrace : (rightGram V).trace.re = q / 2 := by
    simpa only [rightGram, Matrix.trace_sum, Complex.re_sum, hsSquare] using hq
  rw [reflected_hs_factor V hX.posSemidef.inv.isHermitian]
  have h := weighted_trace_sq_ge hX hB hn
  rw [htrace] at h
  nlinarith

end Papers.LowTotalDegree.RevisedTensor
