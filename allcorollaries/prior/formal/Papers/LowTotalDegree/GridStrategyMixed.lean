module

public import Papers.LowTotalDegree.GridStrategySquare
public import Papers.LowTotalDegree.MixedPurification
import Mathlib.Tactic

/-! The grid table predictor on the original right space, including a mixed state. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison StrategyMatrix RevisedTensor MixedRounding
open _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

variable {F S N H G I : Type} [Fintype F] [Nonempty F] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H] [Fintype G]
  [Fintype I] {m : ℕ}

omit [Fintype F] [Nonempty F] [Nonempty S] [DecidableEq S]
  [DecidableEq N] [DecidableEq H] [Fintype I] in
theorem grid_group_compress {D L Q A : Type} [Fintype L] [DecidableEq A]
    (V : Matrix N D ℂ) (eval : L → Q → A) (K : L → Matrix N N ℂ) (q : Q) (a : A) :
    grp eval (fun l => Vᴴ * K l * V) q a = Vᴴ * grp eval K q a * V := by
  simp only [grp, Matrix.mul_sum, Matrix.sum_mul]

set_option maxHeartbeats 450000 in
-- The two samplers and table aggregation commute with both support frames.
open scoped Classical in
theorem grid_table_rectangular
    (hm : 0 < m) (base : F) {C : Set (F → S)}
    {α : ℝ} (hα : 0 ≤ α) (hsmall : 64 * (m : ℝ) * α ≤ 1)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (A : Fin m → Point m F → G → Matrix N N ℂ) (hA : ∀ i q, IsPOVM (A i q))
    (word : Fin m → Point m F → G → F → S) (hw : ∀ i q g, word i q g ∈ C)
    (U : OrderedPoints m F → (S × S) → Matrix N N ℂ) (hU : ∀ t, IsPOVM (U t))
    (B : Point m F → S → Matrix H H ℂ) (hB : ∀ q, IsPOVM (B q))
    (Z : Matrix N H ℂ) :
    let δa := 𝔼 t : AxisSingle m F, rectLoss Z (axisEvaluationMeasurement base A word t) (B t.2)
    let δp := 𝔼 t : HiddenPair (Point m F), rectLoss Z (gridPairEvaluation U t) (B (hiddenTested t))
    ∃ T : (Point m F → S) → Matrix H H ℂ, IsPOVM T ∧
      (𝔼 t : AxisSingle m F,
        rectLoss Z (axisEvaluationMeasurement base A word t) (grp id T t.2)) ≤
        (2 : ℝ) ^ 130 * ((m : ℝ) * δa + δp) := by
  have hρ := Matrix.posSemidef_conjTranspose_mul_self Z
  obtain ⟨J, T, hJ, hT, hRep⟩ := positive_support_decomposition hρ
  obtain ⟨V, X, hV, hX, _, hZ⟩ := rectangular_support hJ hT hRep
  let A₀ (i : Fin m) (q : Point m F) g := Vᴴ * A i q g * V
  let U₀ (t : OrderedPoints m F) g := Vᴴ * U t g * V
  let B₀ (q : Point m F) a := Jᴴ * B q a * J
  have hA₀ (i : Fin m) (q : Point m F) : IsPOVM (A₀ i q) := support_compress_povm V hV _ (hA i q)
  have hU₀ (t : OrderedPoints m F) : IsPOVM (U₀ t) := support_compress_povm V hV _ (hU t)
  have hB₀ (q : Point m F) : IsPOVM (B₀ q) := support_compress_povm J hJ _ (hB q)
  obtain ⟨P, hP, hPcost⟩ := grid_table_square hm base hα hsmall hC A₀ hA₀ word hw U₀ hU₀ B₀ hB₀
    hX.posSemidef
  let P₀ := extendSupport J P (fun _ => Classical.choice (inferInstance : Nonempty S))
  have hP₀ : IsPOVM P₀ := extendSupport_isPOVM J hJ P hP _
  have hP₀compress (l : Point m F → S) : Jᴴ * P₀ l * J = P l :=
    extendSupport_compress J hJ P _ l
  have hAX (t : AxisSingle m F) (a : S) :
      axisEvaluationMeasurement base A₀ word t a =
      Vᴴ * axisEvaluationMeasurement base A word t a * V := grid_group_compress V _ _ _ a
  have hPX (t : HiddenPair (Point m F)) (a : S) :
      gridPairEvaluation U₀ t a = Vᴴ * gridPairEvaluation U t a * V := grid_group_compress V _ _ _ a
  have hQX (q : Point m F) (a : S) : Jᴴ * grp id P₀ q a * J = grp id P q a := by
    rw [← grid_group_compress J]
    simp only [hP₀compress]
  have hax (t : AxisSingle m F) :
      rectLoss Z (axisEvaluationMeasurement base A word t) (B t.2) =
      rectLoss X (axisEvaluationMeasurement base A₀ word t) (B₀ t.2) := by
    calc
      _ = rectLoss (V * X * Jᴴ) (axisEvaluationMeasurement base A word t) (B t.2) :=
        congrArg (fun W => rectLoss W (axisEvaluationMeasurement base A word t) (B t.2)) hZ
      _ = _ := by
        rw [grid_rectLoss_frames _ _ hV hJ]
        simp only [← hAX, B₀]
  have hpx (t : HiddenPair (Point m F)) :
      rectLoss Z (gridPairEvaluation U t) (B (hiddenTested t)) =
      rectLoss X (gridPairEvaluation U₀ t) (B₀ (hiddenTested t)) := by
    calc
      _ = rectLoss (V * X * Jᴴ) (gridPairEvaluation U t) (B (hiddenTested t)) :=
        congrArg (fun W => rectLoss W (gridPairEvaluation U t) (B (hiddenTested t))) hZ
      _ = _ := by
        rw [grid_rectLoss_frames _ _ hV hJ]
        simp only [← hPX, B₀]
  have hqx (t : AxisSingle m F) :
      rectLoss Z (axisEvaluationMeasurement base A word t) (grp id P₀ t.2) =
      rectLoss X (axisEvaluationMeasurement base A₀ word t) (grp id P t.2) := by
    calc
      _ = rectLoss (V * X * Jᴴ) (axisEvaluationMeasurement base A word t) (grp id P₀ t.2) :=
        congrArg (fun W => rectLoss W (axisEvaluationMeasurement base A word t) (grp id P₀ t.2)) hZ
      _ = _ := by
        rw [grid_rectLoss_frames _ _ hV hJ]
        simp only [← hAX, hQX]
  exact ⟨P₀, hP₀, by simpa only [hax, hpx, hqx] using hPcost⟩

omit [Fintype F] [Nonempty F] [Nonempty S] [DecidableEq S] [DecidableEq N] [DecidableEq H] in
/-- Purification on Alice's side, with no change to Bob's POVM. -/
theorem grid_loss_stack [DecidableEq I] (Z : I → Matrix N H ℂ)
    (A : S → Matrix N N ℂ) (B : S → Matrix H H ℂ) :
    rectLoss (MixedPurification.stack Z) (fun a => A a ⊗ₖ (1 : Matrix I I ℂ)) B =
      lossSum Z A B := by
  unfold rectLoss lossSum RectangularRounding.loss
  simp only [MixedPurification.stack_pair, trace_sum, Complex.re_sum, Finset.sum_sub_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [trace_mul_comm]
  simp only [← Matrix.mul_assoc, MixedPurification.lift_mul_stack, MixedPurification.stack_mul,
    MixedPurification.stack_pair, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => congrArg Complex.re ?_
  simpa only [Matrix.mul_assoc] using trace_mul_comm (Z i)ᴴ (A a * Z i * B a)

omit [Fintype F] [Nonempty F] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype I] in
theorem grid_group_lift {L Q A : Type} [Fintype L] [DecidableEq A] [DecidableEq I]
    (eval : L → Q → A) (K : L → Matrix N N ℂ) (q : Q) (a : A) :
    grp eval (fun l => K l ⊗ₖ (1 : Matrix I I ℂ)) q a = grp eval K q a ⊗ₖ (1 : Matrix I I ℂ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [grp, Matrix.sum_apply, kronecker_apply, Finset.sum_mul]

set_option maxHeartbeats 450000 in
-- Perform the computation on the purified support, keeping one original Bob POVM.
open scoped Classical in
theorem grid_table_mixed
    (hm : 0 < m) (base : F) {C : Set (F → S)}
    {α : ℝ} (hα : 0 ≤ α) (hsmall : 64 * (m : ℝ) * α ≤ 1)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (A : Fin m → Point m F → G → Matrix N N ℂ) (hA : ∀ i q, IsPOVM (A i q))
    (word : Fin m → Point m F → G → F → S) (hw : ∀ i q g, word i q g ∈ C)
    (U : OrderedPoints m F → (S × S) → Matrix N N ℂ) (hU : ∀ t, IsPOVM (U t))
    (B : Point m F → S → Matrix H H ℂ) (hB : ∀ q, IsPOVM (B q))
    (Z : I → Matrix N H ℂ) :
    let δa := 𝔼 t : AxisSingle m F, lossSum Z (axisEvaluationMeasurement base A word t) (B t.2)
    let δp := 𝔼 t : HiddenPair (Point m F), lossSum Z (gridPairEvaluation U t) (B (hiddenTested t))
    ∃ T : (Point m F → S) → Matrix H H ℂ, IsPOVM T ∧
      (𝔼 t : AxisSingle m F,
        lossSum Z (axisEvaluationMeasurement base A word t) (grp id T t.2)) ≤
        (2 : ℝ) ^ 130 * ((m : ℝ) * δa + δp) := by
  let AZ (i : Fin m) (q : Point m F) (g : G) := A i q g ⊗ₖ (1 : Matrix I I ℂ)
  let UZ (t : OrderedPoints m F) (g : S × S) := U t g ⊗ₖ (1 : Matrix I I ℂ)
  have klift {L : Type} [Fintype L] (K : L → Matrix N N ℂ) (hK : IsPOVM K) :
      IsPOVM (fun g => K g ⊗ₖ (1 : Matrix I I ℂ)) := by
    let M : Cslib.Quantum.POVM L N := ⟨K, hK.1, hK.2⟩
    let M' := MixedPurification.lift (e := I) M
    exact ⟨M'.posSemidef, M'.sum_effect⟩
  obtain ⟨T, hT, hcost⟩ := grid_table_rectangular hm base hα hsmall hC
    AZ (fun i q => klift _ (hA i q)) word hw UZ (fun t => klift _ (hU t)) B hB
    (MixedPurification.stack Z)
  have hAX (t : AxisSingle m F) :
      axisEvaluationMeasurement base AZ word t =
      fun a => axisEvaluationMeasurement base A word t a ⊗ₖ (1 : Matrix I I ℂ) :=
    funext fun a => grid_group_lift _ _ _ a
  have hUX (t : HiddenPair (Point m F)) :
      gridPairEvaluation UZ t = fun a => gridPairEvaluation U t a ⊗ₖ (1 : Matrix I I ℂ) :=
    funext fun a => grid_group_lift _ _ _ a
  exact ⟨T, hT, by simpa only [hAX, hUX, grid_loss_stack] using hcost⟩

end Papers.LowTotalDegree.Grid
