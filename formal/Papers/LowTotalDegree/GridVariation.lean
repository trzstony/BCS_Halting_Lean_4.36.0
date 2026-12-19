module

public import Papers.LowTotalDegree.GridResampling
public import Papers.LowTotalDegree.GridConstants
public import Papers.LowTotalDegree.RevisedTensor.BlockDilationMass
import Mathlib.Tactic

/-! The triangle and resampling portion of (grid:variation), retaining
question-dependent dilations on both experiments. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Function RevisedTensor
open scoped BigOperators

variable {T I H J N : Type*} [Fintype T] [Fintype I] [Fintype H] [Fintype J] [Fintype N]

/-- Root-mean-square Hilbert–Schmidt norm of a uniformly sampled list. -/
noncomputable def meanHS (F : T → I → Matrix H J ℂ) : ℝ :=
  √(𝔼 t, ∑ i, rectSquare (F t i))

theorem meanHS_add (F G : T → I → Matrix H J ℂ) :
    meanHS (fun t i => F t i + G t i) ≤ meanHS F + meanHS G := by
  let p : T → ℝ := fun _ => (Fintype.card T : ℝ)⁻¹
  have h (F : T → I → Matrix H J ℂ) :
      meanHS F = √(∑ t, p t * ∑ i, rectSquare (F t i)) := by
    unfold meanHS
    congr 1
    rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun t _ => mul_comm _ _
  rw [h, h, h]
  exact rectSquare_weighted_triangle p (fun _ => by positivity) F G

theorem meanHS_sub_comm (F G : T → I → Matrix H J ℂ) :
    meanHS (fun t i => F t i - G t i) = meanHS (fun t i => G t i - F t i) := by
  have h (X : Matrix H J ℂ) : rectSquare (-X) = rectSquare X := by
    simp [rectSquare]
  unfold meanHS
  simp only [← h (G _ _ - F _ _), neg_sub]

/-- Joint reverse triangle inequality for both replaced lists. -/
theorem meanHS_split (X Y U V : T → I → Matrix H J ℂ) :
    meanHS (fun t i => X t i - Y t i) ≤
      meanHS (fun t i => U t i - V t i) +
        meanHS (fun t i => X t i - U t i) + meanHS (fun t i => Y t i - V t i) := by
  have hh (t : T) (i : I) :
      X t i - Y t i = ((U t i - V t i) + (X t i - U t i)) + (V t i - Y t i) := by abel
  simp only [hh]
  refine (meanHS_add (fun t i => (U t i - V t i) + (X t i - U t i))
    (fun t i => V t i - Y t i)).trans ?_
  have he := meanHS_sub_comm V Y
  rw [he]
  have hleft := meanHS_add (fun t i => U t i - V t i) (fun t i => X t i - U t i)
  exact add_le_add hleft le_rfl

omit [Fintype J] in
theorem meanHS_isometry [DecidableEq N] (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (F : T → I → Matrix N N ℂ) :
    meanHS (fun t i => V t * F t i * (V t)ᴴ) = meanHS F := by
  simp only [meanHS, rectSquare_isometry _ (hV _)]

variable {A : Type*} [Fintype A] [Nonempty A] {m : ℕ}

abbrev AxisDraw (m : ℕ) (A : Type*) := Fin m × (Point m A × A)

abbrev OrderedPoints (m : ℕ) (A : Type*) := Point m A × Point m A

/-- Comparison of the resampled residuals after converting the raw trace
inequality to a root-mean-square inequality on the same experiments. -/
theorem meanHS_grid_le_axis (hm : 0 < m) (v : Point m A → I → Matrix N N ℂ) :
    meanHS (fun (t : OrderedPoints m A) i => v t.1 i - v t.2 i) ≤
      √(m : ℝ) * meanHS (fun (t : AxisDraw m A) i =>
        v t.2.1 i - v (update t.2.1 t.1 t.2.2) i) := by
  have h := grid_hs_variation_le_axis hm (fun _ : I => 1) (fun _ => zero_le_one) v
  simp only [one_mul] at h
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ m)] at h'
  simpa only [meanHS, Fintype.expect_prod_type, pairAvg, axisPairAvg] using h'

/-- Operator-to-operator transfer of the variation estimate. Once one-point
replacement and the same-axis mask bound are available, this stitches the
two experiments together; their dilation spaces can be unrelated. In
particular it never assumes independent points fit on an axis. -/
theorem grid_variation_assembly [DecidableEq N] (hm : 0 < m)
    (v : Point m A → I → Matrix N N ℂ)
    (VA : AxisDraw m A → Matrix H N ℂ) (hVA : ∀ t, (VA t)ᴴ * VA t = 1)
    (VP : OrderedPoints m A → Matrix J N ℂ) (hVP : ∀ t, (VP t)ᴴ * VP t = 1)
    (AL AR : AxisDraw m A → I → Matrix H H ℂ)
    (PL PR : OrderedPoints m A → I → Matrix J J ℂ)
    {α d e ε θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (henergy : (m : ℝ) * e ≤ 2 * ε)
    (hθ : θ ≤ 2 * √ε)
    (hA : meanHS (fun t i => AL t i - AR t i) ≤ √(2 * α) * (√d + 2 * √(2 * e)))
    (hAL : meanHS (fun t i => (VA t * v t.2.1 i * (VA t)ᴴ) - AL t i) ≤ 2 * √e)
    (hAR : meanHS (fun t i => (VA t * v (update t.2.1 t.1 t.2.2) i * (VA t)ᴴ) - AR t i) ≤
      2 * √e)
    (hP : meanHS (fun t i => PL t i - VP t * v t.1 i * (VP t)ᴴ) +
      meanHS (fun t i => PR t i - VP t * v t.2 i * (VP t)ᴴ) ≤ 4 * θ) :
    meanHS (fun t i => PL t i - PR t i) ≤ √(2 * (m : ℝ) * α * d) + 20 * √ε := by
  let AX (t : AxisDraw m A) (i : I) := VA t * v t.2.1 i * (VA t)ᴴ
  let AZ (t : AxisDraw m A) (i : I) := VA t * v (update t.2.1 t.1 t.2.2) i * (VA t)ᴴ
  have hA' := meanHS_split AX AZ AL AR
  have haNorm : meanHS (fun (t : AxisDraw m A) i =>
      v t.2.1 i - v (update t.2.1 t.1 t.2.2) i) =
        meanHS (fun t i => AX t i - AZ t i) := by
    rw [← meanHS_isometry VA hVA]
    simp only [AX, AZ, Matrix.sub_mul, Matrix.mul_sub]
  have hGrid := meanHS_grid_le_axis hm v
  rw [haNorm] at hGrid
  have hA'' : meanHS (fun t i => AX t i - AZ t i) ≤
      √(2 * α) * (√d + 2 * √(2 * e)) + 4 * √e := by
    change meanHS (fun t i => AX t i - AL t i) ≤ _ at hAL
    change meanHS (fun t i => AZ t i - AR t i) ≤ _ at hAR
    linarith
  have hGrid' := hGrid.trans (mul_le_mul_of_nonneg_left hA'' (Real.sqrt_nonneg _))
  let PX (t : OrderedPoints m A) (i : I) := VP t * v t.1 i * (VP t)ᴴ
  let PZ (t : OrderedPoints m A) (i : I) := VP t * v t.2 i * (VP t)ᴴ
  have hP' := meanHS_split PL PR PX PZ
  have hpNorm : meanHS (fun t i => PX t i - PZ t i) =
      meanHS (fun (t : OrderedPoints m A) i => v t.1 i - v t.2 i) := by
    rw [← meanHS_isometry VP hVP]
    simp only [PX, PZ, Matrix.sub_mul, Matrix.mul_sub]
  rw [hpNorm] at hP'
  change meanHS (fun t i => PL t i - PX t i) + meanHS (fun t i => PR t i - PZ t i) ≤ _ at hP
  have h := variation_error (d := d) (show (0 : ℝ) ≤ m by positivity) hα hα1 henergy hθ
  linarith

end Papers.LowTotalDegree.Grid
