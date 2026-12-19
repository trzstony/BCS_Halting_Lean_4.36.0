module

public import Papers.LowTotalDegree.RevisedTensor.StateCheckCost
import Mathlib.Tactic

/-! Main.tex §3: compare full lists with two independent outcome indices.
The summation over one index requires a cap on the **sum of Grams**.
An individual contraction bound would cause an unwanted alphabet-size loss. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting
open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N A Q I : Type*} [Fintype N] [DecidableEq N]
  [Fintype A] [Fintype Q] [Fintype I]

omit [Fintype A] [Fintype Q] [Fintype I] in
private theorem gram_right_cap {J : Type*} [Fintype J] (F : J → Matrix N N ℂ)
    (hF : (1 - ∑ j, (F j)ᴴ * F j).PosSemidef) (Y : Matrix N N ℂ) :
    ∑ j, rectSquare (Y * (F j)ᴴ) ≤ rectSquare Y := by
  have h := capped_left_gram Yᴴ F 1
    (by simpa only [Complex.ofReal_one, one_smul] using hF)
  simp only [one_mul, rectSquare_adjoint] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun j _ => by
    rw [← rectSquare_adjoint (Y * (F j)ᴴ), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]

set_option maxHeartbeats 650000 in
-- Nested matrix sums and two weighted Gram comparisons need a larger local budget.
theorem independent_sandwich_change
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (K L : Q → A → Matrix N N ℂ)
    (hK : ∀ x, (1 - ∑ a, (K x a)ᴴ * K x a).PosSemidef)
    (hL : ∀ x, (1 - ∑ a, (L x a)ᴴ * L x a).PosSemidef)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    Real.sqrt (∑ x, p x * ∑ a, ∑ b, ∑ i,
      rectSquare (L x a * W i * (L x b)ᴴ - K x a * W i * (K x b)ᴴ)) ≤
      2 * Real.sqrt (∑ x, p x * ∑ a, rectSquare ((L x a - K x a) * X)) := by
  let F (x : Q) (j : A × A × I) := (L x j.1 - K x j.1) * W j.2.2 * (L x j.2.1)ᴴ
  let G (x : Q) (j : A × A × I) := K x j.1 * W j.2.2 * (L x j.2.1 - K x j.2.1)ᴴ
  have he (x : Q) (j : A × A × I) :
      F x j + G x j = L x j.1 * W j.2.2 * (L x j.2.1)ᴴ -
        K x j.1 * W j.2.2 * (K x j.2.1)ᴴ := by
    simp only [F, G, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hf (x : Q) : (∑ j, rectSquare (F x j)) ≤
      ∑ a, rectSquare ((L x a - K x a) * X) := by
    simp only [Fintype.sum_prod_type, F]
    refine sum_le_sum fun a _ => ?_
    rw [sum_comm (s := univ) (t := (univ : Finset I))]
    exact (sum_le_sum fun i _ => gram_right_cap (L x) (hL x) _).trans
      (state_gram_collapse (L x a - K x a) W hX hl)
  have hg (x : Q) : (∑ j, rectSquare (G x j)) ≤
      ∑ b, rectSquare ((L x b - K x b) * X) := by
    simp only [Fintype.sum_prod_type, G]
    rw [sum_comm (s := univ) (t := (univ : Finset A))]
    refine sum_le_sum fun b _ => ?_
    rw [sum_comm (s := univ) (t := (univ : Finset I))]
    have hfirst (i : I) : (∑ a, rectSquare (K x a * W i * (L x b - K x b)ᴴ)) ≤
        rectSquare ((L x b - K x b) * (W i)ᴴ) := by
      have hh := capped_left_gram (W i * (L x b - K x b)ᴴ) (K x) 1
        (by simpa only [Complex.ofReal_one, one_smul] using hK x)
      simpa only [Matrix.mul_assoc, one_mul,
        ← rectSquare_adjoint ((L x b - K x b) * (W i)ᴴ),
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hh
    exact (sum_le_sum fun i _ => hfirst i).trans
      (state_gram_collapse (L x b - K x b) (fun i => (W i)ᴴ) hX
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hr))
  have htri := rectSquare_weighted_triangle p hp F G
  simp only [he, Fintype.sum_prod_type] at htri ⊢
  rw [two_mul]
  exact htri.trans (add_le_add
    (Real.sqrt_le_sqrt (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (by simpa only [Fintype.sum_prod_type] using hf x) (hp x)))
    (Real.sqrt_le_sqrt (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (by simpa only [Fintype.sum_prod_type] using hg x) (hp x))))

end Papers.LowTotalDegree.BCSHalting
