module

public import Papers.LowTotalDegree.GridGeometry
public import Papers.LowTotalDegree.RevisedTensor.DilationReplacement
import Mathlib.Tactic

/-! Hilbert–Schmidt instance of the grid-to-axis resampling inequality from the
tensor-code appendix. The product-space law includes the diagonal `x = z`. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Function Finset
open scoped BigOperators

variable {A : Type*} [Fintype A] [Nonempty A] {m : ℕ}

/-- Grid pair law after designating the randomly selected slot. -/
noncomputable def pairAvg (F : Point m A → Point m A → ℝ) : ℝ :=
  𝔼 x, 𝔼 z, F x z

/-- Axis pair law: pick a uniform direction and point, and independently resample
the free coordinate. Equivalently, two independent points conditional on the axis. -/
noncomputable def axisPairAvg (F : Fin m → Point m A → Point m A → ℝ) : ℝ :=
  𝔼 i, 𝔼 x, 𝔼 a, F i x (update x i a)

omit [Nonempty A] in
theorem axisPairAvg_nonneg (F : Fin m → Point m A → Point m A → ℝ)
    (h : ∀ i x z, 0 ≤ F i x z) : 0 ≤ axisPairAvg F :=
  expect_nonneg fun i _ => expect_nonneg fun x _ => expect_nonneg fun a _ => h i x (update x i a)

omit [Nonempty A] in
theorem pairAvg_nonneg (F : Point m A → Point m A → ℝ)
    (h : ∀ x z, 0 ≤ F x z) : 0 ≤ pairAvg F :=
  expect_nonneg fun x _ => expect_nonneg fun z _ => h x z

/-- Second-moment form of the appendix variance comparison, with the exact
factor `m`. -/
theorem grid_variation_le_axis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hm : 0 < m) (v : Point m A → E) :
    pairAvg (fun x z => ‖v x - v z‖ ^ 2) ≤
      (m : ℝ) * axisPairAvg (fun _ x z => ‖v x - v z‖ ^ 2) := by
  have he := Fintype.expect_expect_norm_sub_sq_le_sum_expect_expect_norm_sub_update_sq v
  have hM : (m : ℝ) ≠ 0 := by positivity
  unfold pairAvg axisPairAvg
  rw [Fintype.expect_eq_sum_div_card (fun i : Fin m => _), Fintype.card_fin]
  rw [show ∀ s : ℝ, (m : ℝ) * (s / (m : ℝ)) = s from fun s => by field_simp]
  exact he

variable {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]

/-- Embed a weighted list (including a sub-normalized list) of rectangular
matrices in the Euclidean Hilbert–Schmidt coordinate space. -/
noncomputable def listEmbedding (p : K → ℝ) (V : K → Matrix H J ℂ) :
    EuclideanSpace ℂ (K × (J × H)) :=
  WithLp.toLp 2 fun u => (√(p u.1) : ℂ) * V u.1 u.2.2 u.2.1

omit [Fintype K] [Fintype H] [Fintype J] in
theorem listEmbedding_sub (p : K → ℝ) (V W : K → Matrix H J ℂ) :
    listEmbedding p (fun k => V k - W k) = listEmbedding p V - listEmbedding p W := by
  ext u
  simp only [listEmbedding, PiLp.toLp_apply, PiLp.sub_apply, Matrix.sub_apply, mul_sub]

theorem listEmbedding_norm_sq (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (V : K → Matrix H J ℂ) :
    ‖listEmbedding p V‖ ^ 2 = ∑ k, p k * RevisedTensor.rectSquare (V k) := by
  have hr (Y : Matrix H J ℂ) :
      RevisedTensor.rectSquare Y = ∑ j, ∑ i, Complex.normSq (Y i j) := by
    simp only [RevisedTensor.rectSquare, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [listEmbedding, Fintype.sum_prod_type,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt (hp _), Finset.mul_sum, hr]

/-- Apply the grid-to-axis variance comparison to the manuscript's weighted
list of Hilbert–Schmidt residuals. -/
theorem grid_hs_variation_le_axis (hm : 0 < m) (p : K → ℝ) (hp : ∀ k, 0 ≤ p k)
    (V : Point m A → K → Matrix H J ℂ) :
    pairAvg (fun x z => ∑ k, p k * RevisedTensor.rectSquare (V x k - V z k)) ≤
      (m : ℝ) * axisPairAvg (fun _ x z => ∑ k, p k * RevisedTensor.rectSquare (V x k - V z k)) := by
  let E := EuclideanSpace ℂ (K × (J × H))
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have he (x z : Point m A) :
      ‖listEmbedding p (V x) - listEmbedding p (V z)‖ ^ 2 =
        ∑ k, p k * RevisedTensor.rectSquare (V x k - V z k) := by
    rw [← listEmbedding_sub, listEmbedding_norm_sq p hp]
  simpa only [he] using grid_variation_le_axis hm (E := E) (fun x => listEmbedding p (V x))

end Papers.LowTotalDegree.Grid
