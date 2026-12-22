module

public import Papers.LowTotalDegree.RevisedTensor.BlockDilationMass
import Mathlib.Tactic

/-! (M3) for the common-block sampling law of the weighted prediction lemma. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N G I A Q S : Type*} [Fintype N] [Fintype G] [Fintype I] [Fintype A]
  [Fintype Q] [Fintype S] [DecidableEq N] [DecidableEq G] [DecidableEq A]

/-- Three-point mass with the two equal block/point marginals and independent
unconditional points. The conditional collision hypothesis is kept separately. -/
structure CommonBlockLaw (S Q : Type*) [Fintype S] [Fintype Q] where
  point : Q → ℝ
  point_nonneg : ∀ x, 0 ≤ point x
  point_total : ∑ x, point x = 1
  joint : S → Q → Q → ℝ
  joint_nonneg : ∀ s z x, 0 ≤ joint s z x
  marginal : S → Q → ℝ
  marginal_nonneg : ∀ s x, 0 ≤ marginal s x
  marginal_point : ∀ x, ∑ s, marginal s x = point x
  marginal_last : ∀ s z, ∑ x, joint s z x = marginal s z
  marginal_middle : ∀ s x, ∑ z, joint s z x = marginal s x
  independent : ∀ z x, ∑ s, joint s z x = point z * point x

set_option maxHeartbeats 650000 in
-- The proof assembles several nested finite sums with different index orders.
omit [DecidableEq G] in
/-- (M3) with the actual common Naimark lift of the block POVMs.
The contraction holds at any upper bound `η²` for the state's own defect. -/
theorem block_dilation_contraction (law : CommonBlockLaw S Q)
    (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    {η : ℝ} (hη : 0 ≤ η) (hδ : blockDefect law.point M X ≤ η ^ 2) :
    √(checkedListDefect law.point M (fun x a => CFC.sqrt (M x a)) W) ≤
      √((∑ i, blockDefect law.point M (W i)) / 2) + 14 * η := by
  classical
  let V : S → Matrix (N × G) N ℂ := fun s => Dilation.naimarkV (B s)
  let E : S → Q → A → Matrix (N × G) (N × G) ℂ := fun s x a => groupedE (f s x) a
  let K : Q → A → Matrix N N ℂ := fun x a => CFC.sqrt (M x a)
  have hV (s : S) : (V s)ᴴ * V s = 1 := (Dilation.naimark (hB s)).1
  have hE (s : S) (x : Q) (a : A) : (E s x a).IsHermitian := groupedE_adjoint _ _
  have hpE (s : S) (x : Q) (a : A) : E s x a * E s x a = E s x a := groupedE_sq _ _
  have hcE (s : S) (x : Q) : (∑ a, E s x a) = 1 := groupedE_complete _
  have hgrE (s : S) (x : Q) : (∑ a, (E s x a)ᴴ * E s x a) = 1 := by
    simpa only [(hE _ _ _).eq, hpE] using hcE s x
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsqK (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hcM (x : Q) : (∑ a, M x a) = 1 := (hM x).2
  have hcK (x : Q) : (∑ a, K x a * K x a) = 1 := by simpa only [hsqK] using hcM x
  let Z (s : S) (x : Q) (a : A) := localDilationError (V s) (E s x a) (K x a)
  have hZ (s : S) (z : Q) :
      ((4 : ℂ) • (1 : Matrix N N ℂ) - ∑ a, (Z s z a)ᴴ * Z s z a).PosSemidef := by
    rw [show (4 : ℂ) = (↑(4 : ℕ) : ℂ) by norm_num, Nat.cast_smul_eq_nsmul]
    exact dilation_error_uniform (V s) (hV s) (E s z) (K z) (hE s z) (hpE s z)
      (hcE s z) (hK z) (hcK z)
  let err (s : S) (x : Q) := ∑ a, rectSquare (Z s x a * X)
  let comm (x : Q) := ∑ a, rectSquare (K x a * X - X * K x a)
  have herr : (∑ s, ∑ x, law.marginal s x * err s x) ≤ 2 * η ^ 2 := by
    rw [Finset.sum_comm]
    exact (grouped_naimark_error_budget (fun x s => law.marginal s x) law.point
      law.marginal_point law.point_total law.point_nonneg f B hB M hM havg hX).trans
        (mul_le_mul_of_nonneg_left hδ (by norm_num))
  have hcomm : (∑ x, law.point x * comm x) ≤ 2 * η ^ 2 :=
    (block_sqrt_commutator_budget law.point law.point_total law.point_nonneg
      M (fun x a => (hM x).1 a) hcM hX).trans (mul_le_mul_of_nonneg_left hδ (by norm_num))
  let w₁ (u : S × Q) := law.marginal u.1 u.2
  let w₂ (t : S × (Q × Q)) := law.joint t.1 t.2.1 t.2.2
  have hb₁ : (∑ t, w₂ t * err t.1 t.2.2) ≤ 2 * η ^ 2 := by
    simpa only [Fintype.sum_prod_type, w₂, joint_sum_middle _ _ law.marginal_middle]
      using herr
  have hb₂ : (∑ t, w₂ t * err t.1 t.2.1) ≤ 2 * η ^ 2 := by
    simpa only [Fintype.sum_prod_type, w₂, joint_sum_last _ _ law.marginal_last]
      using herr
  have hb₃ : (∑ t, w₂ t * comm t.2.2) ≤ 2 * η ^ 2 := by
    simp only [Fintype.sum_prod_type, w₂]
    rw [joint_sum_middle _ _ law.marginal_middle, joint_sum_left]
    simpa only [law.marginal_point] using hcomm
  let P₁ (u : S × Q) (a : A) := V u.1 * K u.2 a
  let E₁ (u : S × Q) (a : A) := E u.1 u.2 a * V u.1
  let P₂ (t : S × (Q × Q)) (ab : A × A) := V t.1 * (K t.2.1 ab.2 * K t.2.2 ab.1)
  let E₂ (t : S × (Q × Q)) (ab : A × A) := E t.1 t.2.1 ab.2 * E t.1 t.2.2 ab.1 * V t.1
  have he₂ : √(∑ t, w₂ t * ∑ ab, rectSquare ((P₂ t ab - E₂ t ab) * X)) ≤ 4 * √2 * η :=
    pair_lift_cost w₂ (fun t => law.joint_nonneg t.1 t.2.1 t.2.2)
      (fun t => V t.1) (fun t => E t.1 t.2.2) (fun t => E t.1 t.2.1)
      (fun t => K t.2.2) (fun t => K t.2.1)
      (fun t => hgrE t.1 t.2.1) (fun t => hK t.2.2)
      (fun t => hcK t.2.2) (fun t => hZ t.1 t.2.1) X η hη hb₁ hb₂ hb₃
  have he₁ : √(∑ t, w₁ t * ∑ a, rectSquare ((E₁ t a - P₁ t a) * X)) ≤ √2 * η := by
    have hh := Real.sqrt_le_sqrt herr
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hη] at hh
    simpa only [E₁, P₁, Fintype.sum_prod_type, w₁, localDilationError, Z, err] using hh
  have h₁ := one_point_compare w₁ (fun t => law.marginal_nonneg t.1 t.2) P₁ E₁
    (fun t => kraus_lift_gram (V t.1) (hV t.1) (K t.2) (hK t.2) (hcK t.2))
    (fun t => projected_lift_gram (V t.1) (hV t.1) (E t.1 t.2)
      (hE t.1 t.2) (hpE t.1 t.2) (hcE t.1 t.2)) W hX hl hr
  have h₂ := two_point_compare w₂ (fun t => law.joint_nonneg t.1 t.2.1 t.2.2) P₂ E₂
    (fun t => original_pair_gram (V t.1) (hV t.1) (K t.2.2) (K t.2.1)
      (hK t.2.2) (hcK t.2.2) (hK t.2.1) (hcK t.2.1))
    (fun t => ideal_pair_gram (V t.1) (hV t.1) (E t.1 t.2.2) (E t.1 t.2.1)
      (hE t.1 t.2.2) (hpE t.1 t.2.2) (hcE t.1 t.2.2) (hgrE t.1 t.2.1)) W hX hl hr
  have h₁' := h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left he₁ (by norm_num)) _)
  have h₂' := h₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left he₂ (by norm_num)) _)
  simp only [Fintype.sum_prod_type, w₁, E₁, P₁] at h₁'
  simp only [Fintype.sum_prod_type, w₂, E₂, P₂] at h₂'
  rw [original_single_mass law.point law.point_total law.marginal law.marginal_point V hV
    M K hK hsqK hcM W] at h₁'
  rw [original_pair_mass law.point law.point_total law.joint law.independent V hV
    M K hK hsqK hcM W] at h₂'
  have hci := ideal_lifted_mass law.joint law.marginal law.marginal_last f B W hcoll
  dsimp only at hci
  have hd : 0 ≤ ∑ i, blockDefect law.point M (W i) :=
    sum_nonneg fun i _ => blockDefect_nonneg law.point law.point_total law.point_nonneg M K
      hK hsqK hcM (W i)
  have hi : 0 ≤ ∑ s, ∑ z, law.marginal s z * ∑ i, ∑ b, ∑ c, if b ≠ c then
      rectSquare (E s z b * V s * W i * (E s z c * V s)ᴴ) else 0 := by
    refine sum_nonneg fun s _ => sum_nonneg fun z _ => mul_nonneg (law.marginal_nonneg s z)
      (sum_nonneg fun i _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_)
    split
    · rw [rectSquare_entries]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
    · exact le_rfl
  rw [show 2 * (√2 * η) = 2 * √2 * η by ring] at h₁'
  have h₂'' : _ := h₂'
  rw [show 2 * (4 * √2 * η) = 8 * √2 * η by ring] at h₂''
  exact dilation_contraction_arithmetic _ _ _ _ η hd hi hη h₁' hci h₂''

end Papers.LowTotalDegree.RevisedTensor
