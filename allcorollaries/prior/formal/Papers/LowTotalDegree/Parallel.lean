module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The parallel sum inequality `(eq:parallel)`

Source: revised `label-free-final.tex`, Section 2, "Two elementary matrix facts".

The parallel sum of positive matrices is defined variationally by
`⟨v, (P:Q) v⟩ = inf_{x+y=v} (⟨x,Px⟩ + ⟨y,Qy⟩)`, and for commuting inputs it is the scalar
rule `pq/(p+q)` (zero at the origin). A positive linear map `𝓑` on a finite-dimensional
commutative algebra `ℂ^κ` is `𝓑(p) = ∑_k p_k H_k` with `H_k = 𝓑(e_k) ⪰ 0`.

## Main results

* `parallel_scalar` — the per-atom inequality `p⟨x,Hx⟩ + q⟨y,Hy⟩ ≥ (p:q)⟨x+y,H(x+y)⟩`.
* `parallel_sum_ge` — **(eq:parallel)** `𝓑(P):𝓑(Q) ⪰ 𝓑(P:Q)`, in the variational form:
  for every splitting `v = x + y`, `⟨x,𝓑(p)x⟩ + ⟨y,𝓑(q)y⟩ ≥ ⟨v, 𝓑(p:q) v⟩`. Taking the
  infimum over splittings gives exactly the stated Loewner inequality.

The proof follows the source ("the infimum of a sum is at least the sum of the infima"),
with the per-atom bound from the identity
`(p+q)(p⟨x,Hx⟩ + q⟨y,Hy⟩) − pq⟨x+y,H(x+y)⟩ = ⟨px−qy, H(px−qy)⟩ ≥ 0`.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Matrix
open scoped ComplexOrder

variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- The real quadratic form `⟨v, H v⟩`. -/
noncomputable def qform (H : Matrix n n ℂ) (v : n → ℂ) : ℝ := (star v ⬝ᵥ (H *ᵥ v)).re

/-- The scalar parallel sum `p:q = pq/(p+q)`, zero at the origin. -/
noncomputable def parScalar (p q : ℝ) : ℝ := p * q / (p + q)

lemma qform_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (v : n → ℂ) : 0 ≤ qform H v :=
  (Complex.nonneg_iff.mp (hH.dotProduct_mulVec_nonneg v)).1

lemma qform_expand (H : Matrix n n ℂ) (v : n → ℂ) :
    qform H v = (∑ i, ∑ j, star (v i) * H i j * v j).re := by
  unfold qform
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- The sesquilinear double sum `∑ conj(u_i) H_ij w_j`. -/
noncomputable def sform (H : Matrix n n ℂ) (u w : n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (u i) * H i j * w j

lemma qform_eq_sform (H : Matrix n n ℂ) (v : n → ℂ) : qform H v = (sform H v v).re :=
  qform_expand H v

/-- `⟨v, (∑ c_k H_k) v⟩ = ∑ c_k ⟨v, H_k v⟩`. -/
lemma qform_sum_smul (c : κ → ℝ) (H : κ → Matrix n n ℂ) (v : n → ℂ) :
    qform (∑ k, (c k : ℂ) • H k : Matrix n n ℂ) v = ∑ k, c k * qform (H k) v := by
  have hs : sform (∑ k, (c k : ℂ) • H k : Matrix n n ℂ) v v =
      ∑ k, (c k : ℂ) * sform (H k) v v := by
    unfold sform
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    calc ∑ i, ∑ j, ∑ k, star (v i) * ((c k : ℂ) * H k i j) * v j
        = ∑ i, ∑ k, ∑ j, star (v i) * ((c k : ℂ) * H k i j) * v j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, star (v i) * ((c k : ℂ) * H k i j) * v j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
  simp only [qform_eq_sform, hs, Complex.re_sum, Complex.re_ofReal_mul]

/-- The polarization identity behind the per-atom bound, at the level of `ℂ`. -/
lemma parallel_identity_complex (H : Matrix n n ℂ) (p q : ℝ) (x y : n → ℂ) :
    ((p : ℂ) + q) * ((p : ℂ) * sform H x x + (q : ℂ) * sform H y y) -
      (p : ℂ) * q * sform H (x + y) (x + y) =
      sform H ((p : ℂ) • x - (q : ℂ) • y) ((p : ℂ) • x - (q : ℂ) • y) := by
  unfold sform
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_add, star_sub,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- The polarization identity behind the per-atom bound. -/
lemma parallel_identity (H : Matrix n n ℂ) (p q : ℝ) (x y : n → ℂ) :
    (p + q) * (p * qform H x + q * qform H y) - p * q * qform H (x + y) =
      qform H ((p : ℂ) • x - (q : ℂ) • y) := by
  have e : ∀ v, qform H v = (sform H v v).re := fun v => qform_expand H v
  rw [e, e, e, e, ← parallel_identity_complex]
  rw [show ((p : ℂ) + q) = ((p + q : ℝ) : ℂ) by push_cast; ring,
    show (p : ℂ) * q = ((p * q : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]

/-- **Per-atom bound.** For `H ⪰ 0` and `p, q ≥ 0`,
`p⟨x,Hx⟩ + q⟨y,Hy⟩ ≥ (p:q)⟨x+y, H(x+y)⟩`. -/
theorem parallel_scalar {H : Matrix n n ℂ} (hH : H.PosSemidef) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (x y : n → ℂ) :
    parScalar p q * qform H (x + y) ≤ p * qform H x + q * qform H y := by
  unfold parScalar
  have hx := qform_nonneg hH x
  have hy := qform_nonneg hH y
  rcases (add_nonneg hp hq).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, zero_mul]
    positivity
  · have hid := parallel_identity H p q x y
    have hnn := qform_nonneg hH ((p : ℂ) • x - (q : ℂ) • y)
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith

/-- **(eq:parallel).** For a positive linear map `𝓑(p) = ∑_k p_k H_k` on the commutative
algebra `ℝ^κ` (`H_k ⪰ 0`) and positive `p, q`, every splitting `v = x + y` satisfies
`⟨x, 𝓑(p) x⟩ + ⟨y, 𝓑(q) y⟩ ≥ ⟨v, 𝓑(p:q) v⟩`; i.e. `𝓑(P):𝓑(Q) ⪰ 𝓑(P:Q)`. -/
theorem parallel_sum_ge (H : κ → Matrix n n ℂ) (hH : ∀ k, (H k).PosSemidef) (p q : κ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) (x y : n → ℂ) :
    qform (∑ k, (parScalar (p k) (q k) : ℂ) • H k : Matrix n n ℂ) (x + y) ≤
      qform (∑ k, (p k : ℂ) • H k : Matrix n n ℂ) x +
        qform (∑ k, (q k : ℂ) • H k : Matrix n n ℂ) y := by
  rw [qform_sum_smul, qform_sum_smul, qform_sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => parallel_scalar (hH k) (hp k) (hq k) x y

/-- Positivity of `𝓑(P:Q)`: the right side of `(eq:parallel)` is a positive matrix. -/
lemma parScalar_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ parScalar p q := by
  unfold parScalar; positivity

end Papers.LowTotalDegree
