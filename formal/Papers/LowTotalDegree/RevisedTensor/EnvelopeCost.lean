module

public import Papers.LowTotalDegree.RevisedTensor.StateCheck
import Mathlib.Tactic

/-! Spectral witness for the trace cost of the common upper envelope. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The positive spectral projection detects exactly the positive part of a
Hermitian excess. In the cost proof this is used instead of importing trace norms. -/
theorem positive_part_witness {D : Matrix N N ℂ} (hD : D.IsHermitian) :
    ∃ P : Matrix N N ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧ P * P = P ∧ P * D = D⁺ := by
  let U := hD.eigenvectorUnitary
  let α : N → ℂ := fun i => if 0 ≤ hD.eigenvalues i then 1 else 0
  let F := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U
  refine ⟨F (diagonal α), ?_, ?_, ?_, ?_⟩
  · have hp : (diagonal α).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      simp only [α]
      split <;> positivity
    simpa only [F, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
      using hp.mul_mul_conjTranspose_same (U : Matrix N N ℂ)
  · rw [← map_one F, ← map_sub F]
    have hq : ((1 : Matrix N N ℂ) - diagonal α).PosSemidef := by
      rw [show (1 : Matrix N N ℂ) - diagonal α = diagonal (fun i => 1 - α i) by
        calc
          _ = diagonal (fun _ : N => (1 : ℂ)) - diagonal α := by rw [diagonal_one]
          _ = _ := diagonal_sub (fun _ : N => (1 : ℂ)) α,
        Matrix.posSemidef_diagonal_iff]
      intro i
      simp only [α]
      split <;> simp
    simpa only [F, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
      using hq.mul_mul_conjTranspose_same (U : Matrix N N ℂ)
  · rw [← map_mul F, diagonal_mul_diagonal]
    congr 2
    ext i
    simp only [α]
    split <;> simp
  · have he : D = F (diagonal (fun i => (hD.eigenvalues i : ℂ))) :=
      hD.spectral_theorem
    nth_rw 1 [he]
    rw [← map_mul F, diagonal_mul_diagonal, CFC.posPart_def, cfcₙ_eq_cfc, hD.cfc_eq]
    change F (diagonal _) = F (diagonal _)
    congr 2
    ext i
    change α i * (hD.eigenvalues i : ℂ) = ((hD.eigenvalues i)⁺ : ℝ)
    by_cases hi : 0 ≤ hD.eigenvalues i
    · simp [α, hi]
    · simp [α, hi, posPart_eq_zero.mpr (le_of_not_ge hi)]

omit [DecidableEq N] in
/-- Hilbert–Schmidt Cauchy–Schwarz on finite weighted arrays. -/
theorem weighted_trace_cauchy {T A : Type*} [Fintype T] [Fintype A]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (U V : T → A → Matrix N N ℂ) :
    (∑ t, p t * ∑ a, ((U t a)ᴴ * V t a).trace.re) ≤
      √(∑ t, p t * ∑ a, rectSquare (U t a)) *
      √(∑ t, p t * ∑ a, rectSquare (V t a)) := by
  let emb (Y : T → A → Matrix N N ℂ) : EuclideanSpace ℂ (T × (A × (N × N))) :=
    WithLp.toLp 2 fun j => (√(p j.1) : ℂ) * Y j.1 j.2.1 j.2.2.2 j.2.2.1
  have hnorm (Y : T → A → Matrix N N ℂ) :
      ‖emb Y‖ ^ 2 = ∑ t, p t * ∑ a, rectSquare (Y t a) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [emb, Fintype.sum_prod_type, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul,
      Complex.normSq_ofReal, Real.mul_self_sqrt (hp _), rectSquare_entries, Finset.mul_sum]
  have hpairs (t : T) (a : A) (j i : N) :
      star ((√(p t) : ℂ) * U t a i j) * ((√(p t) : ℂ) * V t a i j) =
        (p t : ℂ) * (star (U t a i j) * V t a i j) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [show (p t : ℂ) = (√(p t) : ℂ) * (√(p t) : ℂ) by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp t)]]
    ring
  have htr : (inner ℂ (emb U) (emb V)).re =
      ∑ t, p t * ∑ a, ((U t a)ᴴ * V t a).trace.re := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', ← RCLike.star_def, emb,
      Fintype.sum_prod_type, hpairs,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Finset.mul_sum]
  rw [← htr, ← hnorm, ← hnorm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact re_inner_le_norm (𝕜 := ℂ) (emb U) (emb V)

/-- The positive spectral projection cannot increase a sliced squared norm. -/
theorem rectSquare_projection_le {P : Matrix N N ℂ} (hP : P.PosSemidef)
    (hc : (1 - P).PosSemidef) (hPP : P * P = P) (Y : Matrix N N ℂ) :
    rectSquare (P * Y) ≤ rectSquare Y := by
  have h := (Complex.nonneg_iff.mp (hc.conjTranspose_mul_mul_same Y).trace_nonneg).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub,
    Complex.sub_re] at h
  rw [rectSquare, rectSquare, Matrix.conjTranspose_mul, hP.isHermitian.eq]
  have he : Yᴴ * P * (P * Y) = Yᴴ * P * Y := by
    rw [Matrix.mul_assoc Yᴴ P (P * Y), ← Matrix.mul_assoc P P Y, hPP, ← Matrix.mul_assoc]
  rw [he]
  exact sub_nonneg.mp h

omit [DecidableEq N] in
/-- Factor the covariance difference so Cauchy–Schwarz sees the change U−V. -/
theorem trace_covariance_change (P U V : Matrix N N ℂ) (hP : P.IsHermitian) :
    (P * (U * Uᴴ - V * Vᴴ)).trace.re =
      ((U - V)ᴴ * (P * U)).trace.re + ((P * V)ᴴ * (U - V)).trace.re := by
  have he : U * Uᴴ - V * Vᴴ = U * (U - V)ᴴ + (U - V) * Vᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [he, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.conjTranspose_mul, hP.eq]
  congr 1
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

end Papers.LowTotalDegree.RevisedTensor
