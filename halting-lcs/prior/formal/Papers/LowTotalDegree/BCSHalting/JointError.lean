module

public import Papers.LowTotalDegree.RevisedTensor.BlockContraction
import Mathlib.Tactic

/-! Conditional joint errors against a table that need not be a legal word. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Finset

variable {G A Q : Type*} [Fintype G] [Fintype Q]

open scoped Classical in
/-- For a fixed legal word that errs at the first position, normalized
legal-word separation at the second position forces a conditional error
unless the resampled word already has large average error. -/
theorem conditional_legal_word_error (val : G → A) (μ c : G → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (hc : ∀ k, 0 ≤ c k) (g : G)
    (m : ℝ) (hm₀ : 0 ≤ m)
    (hsep : ∀ k, val k ≠ val g → m / 2 ≤ c g + c k)
    (l₀ : ℝ) (hl : 0 ≤ l₀)
    (hm : (1 / 2 : ℝ) - l₀ ≤ ∑ k ∈ univ.filter (fun k => val k ≠ val g), μ k) :
    m / 2 - 2 * (∑ k, μ k * c k) - l₀ * m ≤ c g := by
  let v := max (m / 2 - c g) 0
  have hv : 0 ≤ v := le_max_right _ _
  have hv₁ : v ≤ m / 2 := max_le (by linarith only [hc g]) (by positivity)
  have hv₂ : m / 2 - c g ≤ v := le_max_left _ _
  have hb (k : G) (hk : val k ≠ val g) : v ≤ c k :=
    max_le (by linarith only [hsep k hk]) (hc k)
  have hmean : (1 / 2 - l₀) * v ≤ ∑ k, μ k * c k := by
    calc
      _ ≤ (∑ k ∈ univ.filter (fun k => val k ≠ val g), μ k) * v :=
        mul_le_mul_of_nonneg_right hm hv
      _ ≤ ∑ k ∈ univ.filter (fun k => val k ≠ val g), μ k * c k := by
        rw [Finset.sum_mul]
        exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hb k (mem_filter.mp hk).2) (hμ k)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
        mul_nonneg (hμ k) (hc k)
  have hL := mul_le_mul_of_nonneg_left hv₁ hl
  nlinarith only [hmean, hv₂, hL]

omit [Fintype G] in
open scoped Classical in
theorem error_sum_covers_disagreement (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (f g k : Q → A) :
    (∑ x, if g x ≠ k x then p x else 0) ≤
      (∑ x, if g x ≠ f x then p x else 0) + ∑ x, if k x ≠ f x then p x else 0 := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h₁ : g x = f x <;> by_cases h₂ : k x = f x
  · simp [h₁, h₂]
  · have h : g x ≠ k x := fun h => h₂ (h.symm.trans h₁)
    rw [ite_eq_left h, ite_eq_right (not_not.mpr h₁), ite_eq_left h₂, zero_add]
  · have h : g x ≠ k x := fun h => h₁ (h.trans h₂)
    rw [ite_eq_left h, ite_eq_left h₁, ite_eq_right (not_not.mpr h₂), add_zero]
  · by_cases h : g x = k x
    · rw [ite_eq_right (not_not.mpr h), ite_eq_left h₁, ite_eq_left h₂]
      exact add_nonneg (hp x) (hp x)
    · rw [ite_eq_left h, ite_eq_left h₁, ite_eq_left h₂]
      exact le_add_of_nonneg_right (hp x)

open scoped Classical in
theorem conditional_block_error {S : Type*} [Fintype S] (law : RevisedTensor.CommonBlockLaw S Q)
    (f : S → Q → G → A)
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (table : Q → A) (s : S) (z : Q) (μ : G → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (g : G) (l₀ : ℝ) (hl : 0 ≤ l₀)
    (hm : (1 / 2 : ℝ) - l₀ ≤ ∑ k ∈ univ.filter (fun k => f s z k ≠ f s z g), μ k) :
    let c (k : G) := ∑ x, if f s x k ≠ table x then law.joint s z x else 0
    (law.marginal s z) / 2 - 2 * (∑ k, μ k * c k) - l₀ * (law.marginal s z) ≤ c g := by
  let c (k : G) := ∑ x, if f s x k ≠ table x then law.joint s z x else 0
  have hc (k : G) : 0 ≤ c k := sum_nonneg fun x _ => by
    split <;> first | exact law.joint_nonneg .. | rfl
  apply conditional_legal_word_error (f s z) μ c hμ hc g _ (law.marginal_nonneg s z) _ l₀ hl hm
  intro k hk
  have hh := hcoll s z g k hk.symm
  have hsum : (∑ x, if f s x g ≠ f s x k then law.joint s z x else 0) +
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) = ∑ x, law.joint s z x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases he : f s x g = f s x k <;> simp [he]
  have hb := error_sum_covers_disagreement (law.joint s z) (law.joint_nonneg s z)
    table (fun x => f s x g) (fun x => f s x k)
  change _ ≤ c g + c k at hb
  rw [law.marginal_last] at hh hsum
  linarith only [hh, hsum, hb]

open scoped Classical in
theorem conditional_double_error {S : Type*} [Fintype S] (law : RevisedTensor.CommonBlockLaw S Q)
    (f : S → Q → G → A)
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (table : Q → A) (s : S) (z : Q) (μ : G → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (l₀ : ℝ) (hl : 0 ≤ l₀)
    (hm : ∀ g, f s z g ≠ table z →
      (1 / 2 : ℝ) - l₀ ≤ ∑ k ∈ univ.filter (fun k => f s z k ≠ f s z g), μ k) :
    let c (k : G) := ∑ x, if f s x k ≠ table x then law.joint s z x else 0
    let q := ∑ g ∈ univ.filter (fun g => f s z g ≠ table z), μ g
    (law.marginal s z) * q / 2 - 2 * q * (∑ k, μ k * c k) -
        l₀ * (law.marginal s z) * q ≤
      ∑ g ∈ univ.filter (fun g => f s z g ≠ table z), μ g * c g := by
  dsimp only
  have hh := sum_le_sum (s := univ.filter (fun g => f s z g ≠ table z))
    (fun g hg => mul_le_mul_of_nonneg_left
      (conditional_block_error law f hcoll table s z μ hμ g l₀ hl (hm g (mem_filter.mp hg).2))
      (hμ g))
  rw [← Finset.sum_mul] at hh
  convert hh using 1; ring

omit [Fintype G] [Fintype Q] in
open scoped Classical in
/-- A label differing from the globally most likely answer has probability at
most one half before conditioning. A pointwise deviation bounds the change. -/
theorem nonmax_label_le_half [Fintype A] (π : A → ℝ) (hp : ∀ a, 0 ≤ π a)
    (h₁ : ∑ a, π a = 1) {a b : A} (hab : a ≠ b) (hmax : π a ≤ π b) :
    π a ≤ 1 / 2 := by
  have hh : (∑ c ∈ ({a, b} : Finset A), π c) ≤ ∑ c, π c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hp c
  rw [h₁, Finset.sum_pair hab] at hh
  linarith only [hh, hmax]

omit [Fintype Q] in
open scoped Classical in
theorem differs_mass_lower [Fintype A] (val : G → A) (μ : G → ℝ)
    (hμ₁ : ∑ g, μ g = 1) (π : A → ℝ) (hp : ∀ a, 0 ≤ π a) (h₁ : ∑ a, π a = 1)
    (table : A) (hmax : ∀ a, π a ≤ π table)
    (l₀ : ℝ)
    (hdev : ∀ a, (∑ k ∈ univ.filter (fun k => val k = a), μ k) - π a ≤ l₀)
    (g : G) (hg : val g ≠ table) :
    (1 / 2 : ℝ) - l₀ ≤ ∑ k ∈ univ.filter (fun k => val k ≠ val g), μ k := by
  have hh := nonmax_label_le_half π hp h₁ hg (hmax _)
  have htot : (∑ k ∈ univ.filter (fun k => val k ≠ val g), μ k) +
      (∑ k ∈ univ.filter (fun k => val k = val g), μ k) = 1 := by
    simpa only [not_not, hμ₁] using
      Finset.sum_filter_add_sum_filter_not univ (fun k => val k ≠ val g) μ
  linarith only [hh, htot, hdev (val g)]

omit [Fintype Q] [Fintype G] in
theorem weighted_error_deviation {J : Type*} [Fintype J]
    (w u v : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, 0 ≤ u j)
    (hu₁ : ∀ j, u j ≤ 1) {s e : ℝ} (hs : 0 ≤ s)
    (hm : ∑ j, w j * u j ≤ s) (hv : ∑ j, w j * (v j) ^ 2 ≤ e) :
    ∑ j, w j * u j * v j ≤ √(s * e) := by
  let A (j : J) := √(w j) * u j
  let B (j : J) := √(w j) * v j
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ A B
  have hp (j : J) : A j * B j = w j * u j * v j := by
    dsimp [A, B]
    rw [show √(w j) * u j * (√(w j) * v j) = (√(w j)) ^ 2 * u j * v j by ring,
      Real.sq_sqrt (hw j)]
  have hc (j : J) : A j ^ 2 = w j * (u j) ^ 2 := by
    simp only [A, mul_pow, Real.sq_sqrt (hw j)]
  have hd (j : J) : B j ^ 2 = w j * (v j) ^ 2 := by
    simp only [B, mul_pow, Real.sq_sqrt (hw j)]
  simp only [hp, hc, hd] at h
  have hU : ∑ j, w j * (u j) ^ 2 ≤ s := by
    refine (sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => ?_).trans hm
    refine mul_le_mul_of_nonneg_left ?_ (hw j)
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hu₁ j) (hu j)
  exact h.trans ((mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hv)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.sqrt_mul hs e).symm)

omit [Fintype Q] [Fintype G] in
theorem weighted_replace_both_errors {J : Type*} [Fintype J]
    (w a b c d : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ j, 0 ≤ b j) (hb₁ : ∀ j, b j ≤ 1)
    (hc : ∀ j, 0 ≤ c j) (hc₁ : ∀ j, c j ≤ 1)
    {s e : ℝ} (hs : 0 ≤ s)
    (hbmean : ∑ j, w j * b j ≤ s) (hcmean : ∑ j, w j * c j ≤ s)
    (hae : ∑ j, w j * (a j - c j) ^ 2 ≤ e)
    (hbe : ∑ j, w j * (b j - d j) ^ 2 ≤ e) :
    ∑ j, w j * a j * b j ≤ (∑ j, w j * c j * d j) + 2 * √(s * e) := by
  have h₁ := weighted_error_deviation w b (fun j => a j - c j) hw hb hb₁ hs hbmean hae
  have h₂ := weighted_error_deviation w c (fun j => b j - d j) hw hc hc₁ hs hcmean hbe
  have hsplit : (∑ j, w j * a j * b j) =
      (∑ j, w j * c j * d j) + (∑ j, w j * b j * (a j - c j)) +
        (∑ j, w j * c j * (b j - d j)) := by
    simp only [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [hsplit]
  linarith only [h₁, h₂]

omit [Fintype Q] [Fintype G] in
theorem joint_error_aggregate {s e J L D : ℝ}
    (hJ : s / 2 - 2 * D - L ≤ J)
    (hD : D ≤ s / 8 + 2 * √(s * e))
    (hL : L ≤ √(s * e)) :
    s / 4 - 5 * √(s * e) ≤ J := by linarith only [hJ, hD, hL]

omit [Fintype Q] [Fintype G] in
/-- For independent point marginals, the product of unconditioned errors
is the second moment of the table error, bounded by eta times its mass. -/
theorem independent_error_product_bound {I X : Type*} [Fintype I] [Fintype X]
    (w : I → ℝ) (p : X → ℝ) (f : I → X → ℝ) (η : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ x, 0 ≤ p x) (hf : ∀ i x, 0 ≤ f i x)
    (hη : ∀ i, ∑ x, p x * f i x ≤ η) :
    (∑ i, w i * ∑ x, ∑ z, (p x * p z) * f i x * f i z) ≤
      η * ∑ i, w i * ∑ x, p x * f i x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hprod : (∑ x, ∑ z, (p x * p z) * f i x * f i z) =
      (∑ x, p x * f i x) * (∑ z, p z * f i z) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hprod, mul_left_comm η (w i)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hη i) (Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hf i x)))
    (hw i)

end Papers.LowTotalDegree.BCSHalting
