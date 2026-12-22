module
public import Papers.LowTotalDegree.BCSHalting.CenterWalkPowerBridge
public import Papers.LowTotalDegree.BCSHalting.UniformSmoothingSlack
public import Papers.LowTotalDegree.BCSHalting.CenterCoefficientBall
import Mathlib.Tactic

/-! The uniform finite compression defect is bounded by two in normalized
Frobenius norm. Convergence on arbitrary bounded center representatives
therefore upgrades to uniform convergence on the coordinate boxes. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterUniformCompression
open Filter Matrix Finset CenterSignRounding CenterCoefficientBall CenterWalkSmoothing
open CenterWalkPowerBridge ALTMatrixSmoothing ALTSmoothingBounds UniformSmoothingSlack
open scoped Topology Matrix.Norms.Frobenius

variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S] [Nonempty S] [Nonempty n]
local notation "M" => Matrix n n ℂ

def defect (A : Atoms J n) (U : S → unitary M) (f : J → ℝ) : ℝ :=
  let X := transition U (form A f)
  ‖center A X - X‖ / Real.sqrt (Fintype.card n)

omit [Nonempty n] in
theorem form_norm_le (A : Atoms J n) (f : J → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    ‖form A f‖ ≤ Real.sqrt (Fintype.card n) := by
  have hcard : (∑ i, weight A i) = (Fintype.card n : ℝ) := by
    have h := trace_form A (fun _ => 1)
    simpa only [form_one, Matrix.trace_one, Complex.natCast_re, mul_one] using h.symm
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq_form, ← hcard]
  apply sum_le_sum
  intro j _
  have h := pow_le_pow_left₀ (abs_nonneg (f j)) (hf j) 2
  rw [sq_abs, one_pow] at h
  exact mul_le_of_le_one_right (weight_nonneg A j) h

theorem defect_le_two (A : Atoms J n) (U : S → unitary M) (f : J → ℝ)
    (hf : ∀ i, |f i| ≤ 1) : defect A U f ≤ 2 := by
  let X := transition U (form A f)
  let t : ℝ := Real.sqrt (Fintype.card n)
  have ht : 0 < t := Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)
  have hX : ‖X‖ ≤ t :=
    (transition_norm_le U (form A f)).trans (form_norm_le A f hf)
  have hh : ‖center A X - X‖ ≤ 2 * t := calc
    ‖center A X - X‖ ≤ ‖center A X‖ + ‖X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ + ‖X‖ := add_le_add (center_trace_norm_le A X) le_rfl
    _ ≤ 2 * t := by rw [two_mul]; exact add_le_add hX hX
  change ‖center A X - X‖ / t ≤ 2
  exact (div_le_iff₀ ht).2 hh

variable {J₀ : ℕ → Type} [∀ i, Fintype (J₀ i)] [∀ i, DecidableEq (J₀ i)]
  {dim : ℕ → ℕ} [∀ i, Nonempty (Fin (dim i))]
local notation "D" i => Matrix (Fin (dim i)) (Fin (dim i)) ℂ

theorem uniform_defect (l : Filter ℕ)
    (A : ∀ i, Atoms (J₀ i) (Fin (dim i))) (U : ∀ i, S → unitary (D i))
    (ht : ∀ f : ∀ i, J₀ i → ℝ, (∀ i j, |f i j| ≤ 1) →
      Tendsto (fun i => defect (A i) (U i) (f i)) l (𝓝 0)) :
    ∃ e : ℕ → ℝ, Tendsto e l (𝓝 0) ∧ (∀ i, 0 ≤ e i) ∧
      ∀ i (f : J₀ i → ℝ), (∀ j, |f j| ≤ 1) → defect (A i) (U i) f ≤ e i := by
  let V i := {f : J₀ i → ℝ // ∀ j, |f j| ≤ 1}
  let _ (i : ℕ) : Nonempty (V i) := ⟨⟨0, fun _ => by simp⟩⟩
  obtain ⟨e, he, he₀, heU⟩ := exists_uniform l V
    (fun i f => defect (A i) (U i) f.val)
    (fun _ _ => by unfold defect; positivity)
    (fun i => ⟨2, by rintro _ ⟨f, rfl⟩; exact defect_le_two (A i) (U i) f.val f.property⟩)
    (fun f => ht (fun i => (f i).val) (fun i => (f i).property))
  exact ⟨e, he, he₀, fun i f hf => heU i ⟨f, hf⟩⟩

end Papers.LowTotalDegree.BCSHalting.CenterUniformCompression
