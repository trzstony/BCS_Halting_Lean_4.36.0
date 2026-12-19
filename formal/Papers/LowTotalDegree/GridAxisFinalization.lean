module

public import Papers.LowTotalDegree.GridFinalization
public import Papers.LowTotalDegree.GridLiftVariation
import Mathlib.Tactic

/-! Original-space finalization specialized to the real grid-axis sampler.
Both separation inputs follow from base-code distance; no global pair-law
assumption is involved. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison Function MixedRounding
open Papers.LowTotalDegree.RectangularRounding
open Papers.LowTotalDegree.Filter
open scoped MatrixOrder ComplexOrder BigOperators

variable {a b e L F S G Z : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype e] [Fintype L] [Fintype F] [Nonempty F] [Fintype S] [DecidableEq S] [Fintype G]

theorem grid_grouped_mixed_error (loc : G → Z → S) (ev : L → Z → S) (x : Z)
    {E : G → Matrix a a ℂ} (hE : IsPOVM E) {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q)
    (X : Matrix a b ℂ) :
    loss X (grp loc E x) (grp ev Q x) =
      ∑ g, ∑ P, if loc g x = ev P x then 0 else (E g * X * Q P * Xᴴ).trace.re := by
  have hmat : ∑ g, ∑ P, E g * X * Q P * Xᴴ = X * Xᴴ := by
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, hQ.2, hE.2, Matrix.mul_one, Matrix.one_mul]
  have htot : (Xᴴ * X).trace.re = ∑ g, ∑ P, (E g * X * Q P * Xᴴ).trace.re := by
    rw [trace_mul_comm Xᴴ X, ← hmat, trace_sum, Complex.re_sum]
    exact sum_congr rfl fun g _ => by rw [trace_sum, Complex.re_sum]
  have hsum : ∑ a, (grp loc E x a * X * grp ev Q x a * Xᴴ).trace.re =
      ∑ g, ∑ P, if loc g x = ev P x then (E g * X * Q P * Xᴴ).trace.re else 0 := by
    calc _ = ∑ g, (E g * X * grp ev Q x (loc g x) * Xᴴ).trace.re := by
          rw [sum_eval loc x (fun a g => (E g * X * grp ev Q x a * Xᴴ).trace.re)]
          exact sum_congr rfl fun a _ => by
            simp only [grp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
            exact Finset.sum_comm
      _ = _ := by
          refine sum_congr rfl fun g _ => ?_
          simp only [grp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
          rw [Finset.sum_filter]
          exact sum_congr rfl fun P _ => by
            by_cases h : loc g x = ev P x <;> simp [h, eq_comm]
  rw [loss, htot, hsum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl fun P _ => by
    by_cases h : loc g x = ev P x <;> simp [h]

variable {m : ℕ}

omit [Fintype e] [Fintype L] [Fintype S] [DecidableEq S] [Fintype G]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty F] in
/-- Mass of each joint draw of a direction and point. -/
noncomputable def axisPointWeight (m : ℕ) (F : Type) [Fintype F] (_ : AxisSingle m F) : ℝ :=
  (Fintype.card (AxisSingle m F) : ℝ)⁻¹

omit [Fintype e] [Fintype L] [Fintype S] [DecidableEq S] [Fintype G]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty F] in
theorem axisPointWeight_expect (f : AxisSingle m F → ℝ) :
    (∑ t, axisPointWeight m F t * f t) = 𝔼 t, f t := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  rfl

omit [Fintype e] [Fintype L] [Fintype S] [DecidableEq S] [Fintype G]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem axisPointWeight_total (hm : 0 < m) : ∑ t, axisPointWeight m F t = 1 := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa only [mul_one, Fintype.expect_const] using
    (axisPointWeight_expect (F := F) (m := m) fun _ => 1)

omit [Fintype e] in
/-- Alice's evaluation measurement for the sampled position. -/
noncomputable def axisEvaluationMeasurement (base : F)
    (E : Fin m → Point m F → G → Matrix a a ℂ)
    (word : Fin m → Point m F → G → F → S) (t : AxisSingle m F) : S → Matrix a a ℂ :=
  grp (word t.1 (axisKey base t.1 t.2)) (E t.1 (axisKey base t.1 t.2)) (t.2 t.1)

/-- Whole-axis error on the unchanged mixed-state coefficient family. -/
noncomputable def wholeAxisLoss (base : F)
    (E : Fin m → Point m F → G → Matrix a a ℂ)
    (word : Fin m → Point m F → G → F → S) (ev : L → Point m F → S)
    (X : e → Matrix a b ℂ) (Q : L → Matrix b b ℂ) : ℝ := by
  classical
  exact ∑ c, 𝔼 i : Fin m, 𝔼 x : Point m F, ∑ g, ∑ p,
    if word i (axisKey base i x) g ≠ axisWord (ev p) i x then
      (E i (axisKey base i x) g * X c * Q p * (X c)ᴴ).trace.re else 0

/-- Actual whole-axis loss is at most twice the evaluated loss when all
restrictions have distance at least one half. The proof uses the same word
and joint outcome weights at both stages. -/
theorem whole_axis_le_doubled (base : F) {C : Set (F → S)}
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → (1 : ℝ) / 2 ≤ distance f g)
    (E : Fin m → Point m F → G → Matrix a a ℂ) (hE : ∀ i q, IsPOVM (E i q))
    (word : Fin m → Point m F → G → F → S) (hw : ∀ i q g, word i q g ∈ C)
    (ev : L → Point m F → S) (hev : ∀ p, IsTensorWord C (ev p))
    (X : e → Matrix a b ℂ) {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) :
    wholeAxisLoss base E word ev X Q ≤ 2 * ∑ t : AxisSingle m F, axisPointWeight m F t *
      lossSum X (axisEvaluationMeasurement base E word t) (grp ev Q t.2) := by
  classical
  unfold wholeAxisLoss
  have he :
      (∑ c, 2 * (𝔼 i : Fin m, 𝔼 x : Point m F,
        loss (X c) (axisEvaluationMeasurement base E word (i, x)) (grp ev Q x))) =
      2 * ∑ t : AxisSingle m F, axisPointWeight m F t *
        lossSum X (axisEvaluationMeasurement base E word t) (grp ev Q t.2) := by
    rw [axisPointWeight_expect, Fintype.expect_prod_type]
    simp only [lossSum, expect_sum_comm, Finset.mul_sum]
  rw [← he]
  refine sum_le_sum fun c _ => ?_
  rw [mul_expect]
  refine expect_le_expect fun i _ => ?_
  have hx (x : Point m F) : update (axisKey base i x) i (x i) = x := by
    simp [axisKey, update_idem]
  let p (q : Point m F) (g : G) (l : L) := (E i q g * X c * Q l * (X c)ᴴ).trace.re
  have hp (q : Point m F) (g : G) (l : L) : 0 ≤ p q g l := by
    unfold p
    simp only [Matrix.mul_assoc]
    exact re_trace_mul_nonneg ((hE i q).1 g) (by
      simpa only [Matrix.mul_assoc] using (hQ.1 l).mul_mul_conjTranspose_same (X c))
  have heq := expect_axis_position base i (fun q a => 2 * loss (X c)
    (grp (word i q) (E i q) a) (grp ev Q (update q i a)))
  simp only [hx, ← mul_expect] at heq
  unfold axisEvaluationMeasurement
  rw [heq, mul_expect]
  refine expect_le_expect fun x _ => ?_
  let k := axisKey base i x
  have hu (t : F) : update k i t = update x i t := by
    simp [k, axisKey, update_idem]
  have hgroup (t : F) :
      loss (X c) (grp (word i k) (E i k) t) (grp ev Q (update k i t)) =
        ∑ g, ∑ l, mismatch (word i k g t) (ev l (update x i t)) * p k g l := by
    let loc := fun g (y : Point m F) => word i k g (y i)
    have h := grid_grouped_mixed_error loc ev (update k i t) (hE i k) hQ (X c)
    simp only [loc, Function.update_self, hu] at h
    have hh : grp (fun g (y : Point m F) => word i k g (y i)) (E i k) (update x i t) =
        grp (word i k) (E i k) t := by
      funext a
      simp only [grp, Function.update_self]
    rw [hh] at h
    rw [hu]
    refine h.trans ?_
    simp only [mismatch, p]
    exact sum_congr rfl fun g _ => sum_congr rfl fun l _ => by
      by_cases hh : word i k g t = ev l (update x i t) <;> simp [hh]
  change (∑ g, ∑ l, if word i k g ≠ axisWord (ev l) i x then p k g l else 0) ≤
    2 * (𝔼 t, loss (X c) (grp (word i k) (E i k) t) (grp ev Q (update k i t)))
  simp only [hgroup, expect_sum_comm, ← expect_mul, Finset.mul_sum]
  refine sum_le_sum fun g _ => sum_le_sum fun l _ => ?_
  change (if word i k g ≠ axisWord (ev l) i x then p k g l else 0) ≤
    2 * (distance (word i k g) (axisWord (ev l) i x) * p k g l)
  by_cases hh : word i k g = axisWord (ev l) i x
  · simp [hh, distance]
  · rw [ite_eq_left hh, ← mul_assoc]
    have hhD := hC _ (hw i k g) _ (hev l i x) hh
    have hle : (1 : ℝ) ≤ 2 * distance (word i k g) (axisWord (ev l) i x) := by linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (hp k g l)

/-- Grid-specific original-space rounding. The exact remaining analytic
premise is the existence of a single Bob table POVM on the original
space with evaluation error at most r₀. -/
theorem grid_original_space_finalize [Nonempty L]
    (hm : 0 < m) (base : F) {C : Set (F → S)} {α : ℝ} (hα : 0 ≤ α)
    (hsmall : 64 * (m : ℝ) * α ≤ 1)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (E : Fin m → Point m F → G → Matrix a a ℂ) (hE : ∀ i q, IsPOVM (E i q))
    (word : Fin m → Point m F → G → F → S) (hw : ∀ i q g, word i q g ∈ C)
    (ev : L → Point m F → S) (hInjective : Function.Injective ev)
    (hev : ∀ p, IsTensorWord C (ev p))
    {B : Point m F → S → Matrix b b ℂ} (hB : ∀ x, IsPOVM (B x))
    (X : e → Matrix a b ℂ) (hX1 : (rightDensity X).trace = 1)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) {δ r₀ : ℝ} (hδ : 0 ≤ δ)
    (hAB : (∑ t : AxisSingle m F, axisPointWeight m F t *
      lossSum X (axisEvaluationMeasurement base E word t) (B t.2)) = δ)
    (hr : (∑ t : AxisSingle m F, axisPointWeight m F t *
      lossSum X (axisEvaluationMeasurement base E word t) (grp ev Q t.2)) ≤ r₀) :
    ∃ (P' : L → Matrix a a ℂ) (Q' : L → Matrix b b ℂ), IsProjMeas P' ∧ IsProjMeas Q' ∧
      (𝔼 x : Point m F, lossSum X (grp ev P' x) (B x)) ≤ 256 * (r₀ + δ) ∧
      lossSum X P' Q' ≤ 256 * (r₀ + δ) ∧
      wholeAxisLoss base E word ev X Q' ≤ 256 * (r₀ + δ) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hs := separation_half hα hm hsmall
  have hsep (p q : L) (hne : p ≠ q) :
      (1 : ℝ) / 2 ≤ ∑ t : AxisSingle m F, axisPointWeight m F t *
        (if ev p t.2 = ev q t.2 then 0 else 1) := by
    rw [axisPointWeight_expect, Fintype.expect_prod_type]
    have hx (x : Point m F) : (if ev p x = ev q x then (0 : ℝ) else 1) =
        mismatch (ev p x) (ev q x) := by
      by_cases h : ev p x = ev q x <;> simp [h, mismatch]
    simp only [hx]
    change (1 : ℝ) / 2 ≤ 𝔼 _i : Fin m, distance (ev p) (ev q)
    rw [Fintype.expect_const]
    have hh := distance_tensor_ge (show 0 ≤ 1 - α by linarith [hs.1]) hC
      (hev p) (hev q) (fun he => hne (hInjective he))
    exact hs.2.trans hh
  have hA (t : AxisSingle m F) : IsPOVM (axisEvaluationMeasurement base E word t) :=
    Merge.group_isPOVM (fun x g => word t.1 (axisKey base t.1 t.2) g x)
      (hE _ _) (t.2 t.1)
  obtain ⟨P', Q', hP', hQ', h1, h2, h3⟩ :=
    original_space_finalize (axisPointWeight m F) (fun _ => by unfold axisPointWeight; positivity)
      (axisPointWeight_total (F := F) hm) Prod.snd ev hA hB X hX1 hQ hδ hsep hAB hr
      (wholeAxisLoss base E word ev X)
      (fun _ hQ' => whole_axis_le_doubled base (fun f hf g hg hne => hs.1.trans (hC f hf g hg hne))
        E hE word hw ev hev X hQ')
  rw [axisPointWeight_expect, Fintype.expect_prod_type] at h1
  change (𝔼 _i : Fin m, 𝔼 x, lossSum X (grp ev P' x) (B x)) ≤ _ at h1
  rw [Fintype.expect_const] at h1
  exact ⟨P', Q', hP', hQ', h1, h2, h3⟩

end Papers.LowTotalDegree.Grid
