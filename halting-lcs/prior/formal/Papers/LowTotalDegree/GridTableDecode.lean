module

public import Papers.LowTotalDegree.GridAxisFinalization
public import Papers.LowTotalDegree.GridDecodingWeights
import Mathlib.Tactic

/-! Turn one original Bob POVM for arbitrary tables into one for legal tables. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison MixedRounding RectangularRounding
open _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators MatrixOrder ComplexOrder

variable {F S N H I : Type} [Fintype F] [Nonempty F] [Fintype S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H] [Fintype I] {m : ℕ}

omit [Fintype F] [Nonempty F] [Fintype S] [DecidableEq N] [DecidableEq H] [Fintype H] [Fintype I] in
theorem grid_group_decode {T L Q : Type} [Fintype T] [Fintype L] [DecidableEq L]
    (decode : T → L) (ev : L → Q → S) (M : T → Matrix H H ℂ) (q : Q) (a : S) :
    grp ev (Merge.group (fun (_ : Unit) t => decode t) M ()) q a =
      grp (fun t => ev (decode t)) M q a := by
  classical
  simp only [grp, Merge.group, sum_filter, ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (decode t)]
  · by_cases h : ev (decode t) q = a <;> simp [h]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

set_option maxHeartbeats 450000 in
-- Expand each grouped moment and use the conditional law at its raw mass.
open scoped Classical in
theorem grid_decode_POVM {L : Type} [Fintype L]
    (hm : 0 < m) (base : F) (C : Finset (F → S)) (hC : C.Nonempty)
    (A : Fin m → Point m F → C → Matrix N N ℂ) (hA : ∀ i q, IsPOVM (A i q))
    (Z : I → Matrix N H ℂ) (T : (Point m F → S) → Matrix H H ℂ) (hT : IsPOVM T)
    (decode : (Point m F → S) → L) (ev : L → Point m F → S)
    {R : ℝ} (hR : 0 ≤ R) (hrob : ∀ f, distance (ev (decode f)) f ≤ R * axisCodeDistance C hC f) :
    ∃ Q : L → Matrix H H ℂ, IsPOVM Q ∧
      (𝔼 t : AxisSingle m F,
        lossSum Z (axisEvaluationMeasurement base A (fun _ _ g => g.val) t) (grp ev Q t.2)) ≤
      (1 + R) * 𝔼 t : AxisSingle m F,
        lossSum Z (axisEvaluationMeasurement base A (fun _ _ g => g.val) t) (grp id T t.2) := by
  let K := Merge.group (fun (_ : Unit) f => decode f) T ()
  have hK : IsPOVM K := Merge.group_isPOVM _ hT ()
  let w (f : Point m F → S) (i : Fin m) (q : Point m F) (g : C) :=
    ∑ j, (A i q g * Z j * T f * (Z j)ᴴ).trace.re
  let μ (f : Point m F → S) := ∑ j, (Z j * T f * (Z j)ᴴ).trace.re
  have hμ (f : Point m F → S) : 0 ≤ μ f := sum_nonneg fun j _ =>
    (Complex.nonneg_iff.mp ((hT.1 f).mul_mul_conjTranspose_same (Z j)).trace_nonneg).1
  have hw (f : Point m F → S) (i : Fin m) (q : Point m F) (g : C) : 0 ≤ w f i q g :=
    sum_nonneg fun j _ => re_trace_mul_nonneg ((hA i q).1 g)
      ((hT.1 f).mul_mul_conjTranspose_same (Z j)) |>.trans_eq (by simp only [Matrix.mul_assoc])
  have hsum (f : Point m F → S) (i : Fin m) (q : Point m F) : ∑ g, w f i q g = μ f := by
    unfold w μ
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.sum_mul,
      (hA i q).2, Matrix.one_mul]
  have hcast (f : Point m F → S) := grid_decode_weighted hm C hC base (w f) (hw f) (μ f) (hμ f)
    (hsum f) f (ev (decode f)) hR (hrob f)
  have hintegrate (val : (Point m F → S) → Point m F → S) :
      (𝔼 t : AxisSingle m F,
        lossSum Z (axisEvaluationMeasurement base A (fun _ _ g => g.val) t) (grp val T t.2)) =
      ∑ f, axisEvaluationError C base (w f) (val f) := by
    simp only [Fintype.expect_prod_type, axisEvaluationError, ← expect_sum_comm]
    refine expect_congr rfl fun i _ => expect_congr rfl fun q _ => ?_
    let Ax := axisEvaluationMeasurement base A (fun _ _ g => g.val) (i,q)
    have hh (j : I) : loss (Z j) Ax (grp val T q) =
        ∑ g : C, ∑ f, if g.val (q i) = val f q then 0 else
          (A i (axisKey base i q) g * Z j * T f * (Z j)ᴴ).trace.re :=
      grid_grouped_mixed_error (fun (g : C) => g.val)
        (fun f (_ : F) => val f q) (q i) (hA i (axisKey base i q)) hT (Z j)
    change (∑ j, loss (Z j) Ax (grp val T q)) = _
    simp only [hh, w, sum_mul]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun f _ => sum_congr rfl fun j _ => ?_
    by_cases h : g.val (q i) = val f q
    · simp [h, mismatch]
    · simp [h, Ne.symm h, mismatch]
  refine ⟨K, hK, ?_⟩
  have heq (t : AxisSingle m F) :
      grp ev K t.2 = grp (fun f => ev (decode f)) T t.2 :=
    funext (grid_group_decode decode ev T t.2)
  rw [show (𝔼 t : AxisSingle m F,
      lossSum Z (axisEvaluationMeasurement base A (fun _ _ g => g.val) t) (grp ev K t.2)) =
      (𝔼 t : AxisSingle m F,
        lossSum Z (axisEvaluationMeasurement base A (fun _ _ g => g.val) t)
          (grp (fun f => ev (decode f)) T t.2)) from expect_congr rfl fun t _ => by rw [heq],
    hintegrate, hintegrate id, Finset.mul_sum]
  exact sum_le_sum fun f _ => hcast f

end Papers.LowTotalDegree.Grid
