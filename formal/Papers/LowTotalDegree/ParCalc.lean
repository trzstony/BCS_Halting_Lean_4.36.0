module

public import Papers.LowTotalDegree.Score
import Mathlib.Tactic

/-!
# Computing parallel sums: congruence and the diagonal case

Source: revised `label-free-final.tex`, Section 2 ("Two elementary matrix facts": the parallel
sum is "covariant under invertible congruence", and "for commuting inputs this is the scalar rule
`pq/(p+q)`").

## Main results

* `par_congr` — `⟨w, (KPK^* : KQK^*) w⟩ = ⟨K^*w, (P:Q) K^*w⟩` for invertible `K`.
* `par_diagonal` — for diagonal `P = diag(p)`, `Q = diag(q)` with `p ≥ 0`, `q > 0`,
  `⟨z, (P:Q) z⟩ = ∑_k p_k q_k/(p_k + q_k) |z_k|²`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Score

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder

omit [DecidableEq ι] in
lemma qf_congr (K P : Matrix ι ι ℂ) (x : ι → ℂ) : qf (K * P * Kᴴ) x = qf P (Kᴴ *ᵥ x) := by
  unfold qf
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose,
    ← dotProduct_mulVec]

/-- **Covariance under invertible congruence.** -/
theorem par_congr (K Kinv P Q : Matrix ι ι ℂ) (h : Kinv * K = 1) (h' : K * Kinv = 1)
    (w : ι → ℂ) : par (K * P * Kᴴ) (K * Q * Kᴴ) w = par P Q (Kᴴ *ᵥ w) := by
  unfold par
  simp only [qf_congr, mulVec_sub]
  -- `x ↦ Kᴴ x` is a bijection
  have hbij : Function.Bijective (fun x : ι → ℂ => Kᴴ *ᵥ x) := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨Kinvᴴ *ᵥ y, ?_⟩⟩
    · have := congrArg (fun z => Kinvᴴ *ᵥ z) hxy
      simpa [mulVec_mulVec, ← conjTranspose_mul, h', conjTranspose_one] using this
    · simp [mulVec_mulVec, ← conjTranspose_mul, h, conjTranspose_one]
  exact (Equiv.ofBijective _ hbij).iInf_comp (g := fun y => qf P y + qf Q (Kᴴ *ᵥ w - y))

lemma qf_diagonal (c : ι → ℝ) (x : ι → ℂ) :
    qf (diagonal fun k => (c k : ℂ)) x = ∑ k, c k * Complex.normSq (x k) := by
  unfold qf
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [RCLike.star_def, mul_left_comm, Complex.re_ofReal_mul, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re]

/-- The scalar parallel sum: `p|x|² + q|z−x|² ≥ pq/(p+q) |z|²`, with equality at
`x = q/(p+q) z`. -/
lemma scalar_par {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (z x : ℂ) :
    p * q / (p + q) * Complex.normSq z ≤ p * Complex.normSq x + q * Complex.normSq (z - x) := by
  have hpq : 0 < p + q := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hpq]
  -- `(p+q)(p|x|² + q|z−x|²) − pq|z|² = |p x − q (z − x)|²`
  have key : (p + q) * (p * Complex.normSq x + q * Complex.normSq (z - x)) - p * q *
      Complex.normSq z = Complex.normSq ((p : ℂ) * x - (q : ℂ) * (z - x)) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  nlinarith [Complex.normSq_nonneg ((p : ℂ) * x - (q : ℂ) * (z - x))]

lemma scalar_par_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (z : ℂ) :
    p * Complex.normSq ((q / (p + q) : ℝ) * z) + q * Complex.normSq (z - (q / (p + q) : ℝ) * z) =
      p * q / (p + q) * Complex.normSq z := by
  have hpq : 0 < p + q := by linarith
  have h1 : z - ((q / (p + q) : ℝ) : ℂ) * z = ((p / (p + q) : ℝ) : ℂ) * z := by
    have : (q / (p + q) : ℝ) = 1 - p / (p + q) := by field_simp; ring
    rw [this]; push_cast; ring
  rw [h1, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
  field_simp
  ring

/-- **The diagonal parallel sum.** -/
theorem par_diagonal (p q : ι → ℝ) (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 < q k)
    (z : ι → ℂ) :
    par (diagonal fun k => (p k : ℂ)) (diagonal fun k => (q k : ℂ)) z =
      ∑ k, p k * q k / (p k + q k) * Complex.normSq (z k) := by
  have hP : (diagonal fun k => (p k : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun k => by exact_mod_cast hp k
  have hQ : (diagonal fun k => (q k : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun k => by exact_mod_cast (hq k).le
  refine le_antisymm ?_ (le_ciInf fun x => ?_)
  · refine (par_le hP hQ z fun k => ((q k / (p k + q k) : ℝ) : ℂ) * z k).trans (le_of_eq ?_)
    rw [qf_diagonal, qf_diagonal, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun k _ => scalar_par_eq (hp k) (hq k) (z k)
  · rw [qf_diagonal, qf_diagonal, ← Finset.sum_add_distrib]
    exact sum_le_sum fun k _ => scalar_par (hp k) (hq k) (z k) (x k)

end Papers.LowTotalDegree.Score
