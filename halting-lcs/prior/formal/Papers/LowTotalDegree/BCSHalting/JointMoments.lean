module

public import Papers.LowTotalDegree.BCSHalting.JointError
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Finset RevisedTensor
variable {S Q : Type*} [Fintype S] [Fintype Q]

theorem joint_avg_first (law : CommonBlockLaw S Q) (F : S → Q → ℝ) :
    (∑ s, ∑ z, ∑ x, law.joint s z x * F s z) = ∑ s, ∑ z, law.marginal s z * F s z := by
  simp only [← Finset.sum_mul, law.marginal_last]

theorem joint_avg_second (law : CommonBlockLaw S Q) (F : S → Q → ℝ) :
    (∑ s, ∑ z, ∑ x, law.joint s z x * F s x) = ∑ s, ∑ x, law.marginal s x * F s x := by
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul, law.marginal_middle]

theorem joint_avg_independent (law : CommonBlockLaw S Q) (f g : Q → ℝ) :
    (∑ s, ∑ z, ∑ x, law.joint s z x * f z * g x) =
      (∑ z, law.point z * f z) * (∑ x, law.point x * g x) := by
  rw [sum_comm, Finset.sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, law.independent]
  ring

theorem joint_avg_weighted_point (law : CommonBlockLaw S Q) (F : S → Q → ℝ) (f : Q → ℝ)
    (hf : ∀ x, ∑ s, law.marginal s x * F s x = law.point x * f x) :
    (∑ s, ∑ x, law.marginal s x * F s x) = ∑ x, law.point x * f x := by
  rw [sum_comm]
  simp only [hf]

/-- Equation (e7) for the common-block law. Each replacement uses the
correct marginal at its own position; only the unconditioned factors
are made independent. -/
theorem common_block_error_product {I : Type*} [Fintype I]
    (law : CommonBlockLaw S Q) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F : I → S → Q → ℝ) (f : I → Q → ℝ)
    (hF : ∀ i s x, 0 ≤ F i s x ∧ F i s x ≤ 1)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    (hmean : ∀ i x, ∑ s, law.marginal s x * F i s x = law.point x * f i x)
    (hcap : ∀ i, ∑ x, law.point x * f i x ≤ 1 / 8) (ε : ℝ)
    (hvar : (∑ i, w i * ∑ s, ∑ x, law.marginal s x * (F i s x - f i x) ^ 2) ≤ ε) :
    let s := ∑ i, w i * ∑ x, law.point x * f i x
    (∑ i, w i * ∑ b, ∑ z, ∑ x, law.joint b z x * F i b z * F i b x)
      ≤ s / 8 + 2 * √(s * ε) := by
  let J := I × S × Q × Q
  let W (j : J) := w j.1 * law.joint j.2.1 j.2.2.1 j.2.2.2
  let A (j : J) := F j.1 j.2.1 j.2.2.1
  let B (j : J) := F j.1 j.2.1 j.2.2.2
  let C (j : J) := f j.1 j.2.2.1
  let D (j : J) := f j.1 j.2.2.2
  let s := ∑ i, w i * ∑ x, law.point x * f i x
  have hsum (g : J → ℝ) : (∑ j, W j * g j) =
      ∑ i, w i * ∑ b, ∑ z, ∑ x, law.joint b z x * g (i, b, z, x) := by
    dsimp only [J]
    simp only [Fintype.sum_prod_type, W, Finset.mul_sum, mul_assoc]
  have hb : (∑ j, W j * B j) ≤ s := by
    rw [hsum]
    simp only [B, joint_avg_second, joint_avg_weighted_point law _ _ (hmean _), s, le_refl]
  have hc : (∑ j, W j * C j) ≤ s := by
    rw [hsum]
    simp only [C, joint_avg_first]
    have h (i : I) :
        (∑ b, ∑ z, law.marginal b z * f i z) = ∑ z, law.point z * f i z := by
      rw [sum_comm]
      simp only [← Finset.sum_mul, law.marginal_point]
    simp only [h, s, le_refl]
  have hv₁ : (∑ j, W j * (A j - C j)^2) ≤ ε := by
    rw [hsum]
    simpa only [A, C, joint_avg_first] using hvar
  have hv₂ : (∑ j, W j * (B j - D j)^2) ≤ ε := by
    rw [hsum]
    simpa only [B, D, joint_avg_second] using hvar
  have hprod := weighted_replace_both_errors W A B C D
    (fun j => mul_nonneg (hw _) (law.joint_nonneg ..))
    (fun j => (hF ..).1) (fun j => (hF ..).2)
    (fun j => (hf ..).1) (fun j => (hf ..).2)
    (sum_nonneg fun i _ => mul_nonneg (hw i)
      (sum_nonneg fun x _ => mul_nonneg (law.point_nonneg x) (hf i x).1)) hb hc hv₁ hv₂
  have hmul (a b : J → ℝ) : (∑ j, W j * a j * b j) =
      ∑ i, w i * ∑ v, ∑ z, ∑ x, law.joint v z x * a (i, v, z, x) * b (i, v, z, x) := by
    dsimp only [J]
    simp only [Fintype.sum_prod_type, W, Finset.mul_sum, mul_assoc]
  rw [hmul, hmul] at hprod
  change _ ≤ s / 8 + 2 * √(s * ε)
  simp only [A, B, C, D, joint_avg_independent] at hprod
  have hcap' :
      (∑ i, w i * ((∑ z, law.point z * f i z) * (∑ x, law.point x * f i x))) ≤ s / 8 := by
    have hh := independent_error_product_bound w law.point f (1 / 8) hw law.point_nonneg
      (fun i x => (hf i x).1) hcap
    have h (i : I) :
        (∑ x, ∑ z, (law.point x * law.point z) * f i x * f i z) =
          (∑ x, law.point x * f i x) * (∑ z, law.point z * f i z) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
      refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
      ring
    rw [show (∑ i, w i * ∑ x, law.point x * f i x) = s from rfl] at hh
    simp only [h] at hh
    linarith only [hh]
  linarith only [hprod, hcap']

open scoped Classical in
/-- The global integral of the local legal-word estimate, including
zero-mass block/point pairs. -/
theorem common_block_joint_error_lower {I G A : Type*} [Fintype I] [Fintype G]
    (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (hcoll : ∀ b z g k, val b z g ≠ val b z k →
      (∑ x, if val b x g = val b x k then law.joint b z x else 0) ≤
        (∑ x, law.joint b z x) / 2)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (table : I → Q → A) (μ : I → S → G → ℝ) (hμ : ∀ i b g, 0 ≤ μ i b g)
    (D : I → S → Q → ℝ) (hD : ∀ i b x, 0 ≤ D i b x)
    (hdis : ∀ i b z, 0 < law.marginal b z → ∀ g, val b z g ≠ table i z →
      (1 / 2 : ℝ) - D i b z ≤ ∑ k ∈ univ.filter (fun k => val b z k ≠ val b z g), μ i b k) :
    let F := fun i b z => ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z), μ i b g
    let S₁ := ∑ i, w i * ∑ b, ∑ z, law.marginal b z * F i b z
    let P := ∑ i, w i * ∑ b, ∑ z, ∑ x, law.joint b z x * F i b z * F i b x
    let L := ∑ i, w i * ∑ b, ∑ z, D i b z * (law.marginal b z * F i b z)
    S₁ / 2 - 2 * P - L ≤ ∑ i, w i * ∑ b, ∑ z,
      ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z),
        μ i b g * ∑ x, if val b x g ≠ table i x then law.joint b z x else 0 := by
  dsimp only
  let F := fun i b z => ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z), μ i b g
  let score := fun i b z => ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z),
    μ i b g * ∑ x, if val b x g ≠ table i x then law.joint b z x else 0
  have hl (i : I) (b : S) (z : Q) :
      law.marginal b z * F i b z / 2 -
        2 * (∑ x, law.joint b z x * F i b z * F i b x) -
        D i b z * (law.marginal b z * F i b z) ≤ score i b z := by
    by_cases hpos : 0 < law.marginal b z
    · have he := conditional_double_error law val hcoll (table i) b z (μ i b)
        (hμ i b) (D i b z) (hD i b z) (hdis i b z hpos)
      change _ - 2 * F i b z * _ - _ ≤ score i b z at he
      have hc : (∑ k, μ i b k * ∑ x,
            if val b x k ≠ table i x then law.joint b z x else 0) =
          ∑ x, law.joint b z x * F i b x := by
        simp only [Finset.mul_sum]
        rw [sum_comm]
        simp only [F, sum_filter, Finset.mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      have hp : (∑ x, law.joint b z x * F i b z * F i b x) =
          F i b z * (∑ k, μ i b k * ∑ x,
            if val b x k ≠ table i x then law.joint b z x else 0) := by
        rw [hc, Finset.mul_sum]
        exact sum_congr rfl fun x _ => by ring
      rw [hp]
      linarith only [he]
    · have hz := le_antisymm (le_of_not_gt hpos) (law.marginal_nonneg b z)
      have hzero (x : Q) : law.joint b z x = 0 :=
        le_antisymm ((single_le_sum (fun y _ => law.joint_nonneg b z y)
          (mem_univ x)).trans_eq ((law.marginal_last b z).trans hz)) (law.joint_nonneg ..)
      simp [hz, hzero, score]
  have hh := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum (s := (univ : Finset S)) fun b _ =>
      sum_le_sum (s := (univ : Finset Q)) fun z _ => hl i b z) (hw i)
  simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, div_eq_mul_inv, F] at hh ⊢
  simp only [← mul_assoc, ← Finset.sum_mul] at hh ⊢
  convert hh using 1
  congr 1
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

open scoped Classical in
/-- Scalar form of (e6), with the actual common law and legal-word
coupling, once the vector moments are supplied. -/
theorem common_block_joint_error {I G A : Type*} [Fintype I] [Fintype G]
    (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (hcoll : ∀ b z g k, val b z g ≠ val b z k →
      (∑ x, if val b x g = val b x k then law.joint b z x else 0) ≤
        (∑ x, law.joint b z x) / 2)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (table : I → Q → A) (μ : I → S → G → ℝ) (hμ : ∀ i b g, 0 ≤ μ i b g)
    (hμ₁ : ∀ i b, ∑ g, μ i b g = 1)
    (f : I → Q → ℝ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    (D : I → S → Q → ℝ) (hD : ∀ i b x, 0 ≤ D i b x)
    (hdis : ∀ i b z, 0 < law.marginal b z → ∀ g, val b z g ≠ table i z →
      (1 / 2 : ℝ) - D i b z ≤ ∑ k ∈ univ.filter (fun k => val b z k ≠ val b z g), μ i b k)
    (F : I → S → Q → ℝ)
    (hF : ∀ i b z, F i b z = ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z), μ i b g)
    (hmean : ∀ i x, ∑ b, law.marginal b x * F i b x = law.point x * f i x)
    (hcap : ∀ i, ∑ x, law.point x * f i x ≤ 1 / 8) (ε : ℝ)
    (hvar : (∑ i, w i * ∑ b, ∑ x, law.marginal b x * (D i b x) ^ 2) ≤ ε)
    (hdev : ∀ i b x, |F i b x - f i x| ≤ D i b x) :
    let s := ∑ i, w i * ∑ x, law.point x * f i x
    s / 4 - 5 * √(s * ε) ≤ ∑ i, w i * ∑ b, ∑ z,
      ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z),
        μ i b g * ∑ x, if val b x g ≠ table i x then law.joint b z x else 0 := by
  let s := ∑ i, w i * ∑ x, law.point x * f i x
  have hs : 0 ≤ s := sum_nonneg fun i _ => mul_nonneg (hw i)
    (sum_nonneg fun x _ => mul_nonneg (law.point_nonneg x) (hf i x).1)
  have hF01 (i b z) : 0 ≤ F i b z ∧ F i b z ≤ 1 := by
    rw [hF, ← hμ₁ i b]
    exact ⟨sum_nonneg fun g _ => hμ i b g,
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ => hμ i b g⟩
  have hvar' : (∑ i, w i * ∑ b, ∑ x, law.marginal b x * (F i b x - f i x) ^ 2) ≤ ε := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun b _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
        (law.marginal_nonneg b x)) (hw i)).trans hvar
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdev i b x) 2
  have hP := common_block_error_product law w hw F f hF01 hf hmean hcap ε hvar'
  have hpoint (i : I) : (∑ b, ∑ z, law.marginal b z * F i b z) =
      ∑ x, law.point x * f i x := joint_avg_weighted_point law _ _ (hmean i)
  have hL := weighted_error_deviation
    (fun j : I × S × Q => w j.1 * law.marginal j.2.1 j.2.2)
    (fun j => F j.1 j.2.1 j.2.2) (fun j => D j.1 j.2.1 j.2.2)
    (fun j => mul_nonneg (hw _) (law.marginal_nonneg ..))
    (fun j => (hF01 ..).1) (fun j => (hF01 ..).2) hs
    (by simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, hpoint, s, le_refl])
    (by simpa only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] using hvar)
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] at hL
  have hL' : (∑ i, w i * ∑ b, ∑ z, D i b z * (law.marginal b z * F i b z)) ≤ √(s * ε) := by
    simp only [mul_left_comm (D _ _ _) (law.marginal _ _), mul_comm (D _ _ _) (F _ _ _)]
    exact hL
  have hJ := common_block_joint_error_lower law val hcoll w hw table μ hμ D hD hdis
  dsimp only at hJ hP
  simp only [← hF, hpoint] at hJ
  exact joint_error_aggregate hJ hP hL'

end Papers.LowTotalDegree.BCSHalting
