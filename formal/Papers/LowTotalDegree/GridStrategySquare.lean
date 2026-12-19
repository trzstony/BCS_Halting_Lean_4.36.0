module

public import Papers.LowTotalDegree.GridStrategyLaw
public import Papers.LowTotalDegree.GridAxisActualBudget
public import Papers.LowTotalDegree.GridConcreteVariation
public import Papers.LowTotalDegree.GridSamplerM3
public import Papers.LowTotalDegree.GridActualOptimizer
public import Papers.LowTotalDegree.RevisedTensor.PowerThreshold
import Mathlib.Tactic

/-! Instantiate all optimizer hypotheses from the two actual grid experiments. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison StrategyMatrix RevisedTensor
open _root_.Papers.LowTotalDegree.Dilation _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators MatrixOrder ComplexOrder

variable {F S N H G : Type} [Fintype F] [Nonempty F] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype G] {m : ℕ}

/-- Group a fine pair measurement by the tested slot, even for a repeated point. -/
def gridPairEvaluation {Q : Type} (U : Q × Q → (S × S) → Matrix N N ℂ)
    (t : HiddenPair Q) : S → Matrix N N ℂ :=
  grp (fun s (b : Bool) => if b then s.2 else s.1) (U t.2) t.1

omit [Fintype N] [DecidableEq N] [Fintype G] [Fintype S] [Nonempty S]
  [DecidableEq S] [Fintype F] [Nonempty F] in
private theorem grid_minor (α_pos : ℝ) (hα : 0 ≤ α_pos) (hm : 0 < m)
    (hsmall : 64 * (m : ℝ) * α_pos ≤ 1) : α_pos ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith only [hsmall, mul_le_mul_of_nonneg_right hm1 hα]

omit [Fintype F] [Nonempty F] [Nonempty S] [DecidableEq N] [Fintype G] in
private theorem grid_uniform_groupEval_eq {Q : Type} [Fintype Q] [ft : Fintype (Q → S)]
    (M : Q → S → Matrix N N ℂ) (X : Matrix N N ℂ)
    (T : (Q → S) → Matrix N N ℂ) :
    (𝔼 q, rectLoss X (M q) (grp id T q)) =
      gridEvalCost (fun _ => (Fintype.card Q : ℝ)⁻¹) M X T := by
  let f₀ := @Pi.instFintype Q (fun _ => S) (fun a b => Classical.propDecidable (a = b)) _ _
  let Cost (i : Fintype (Q → S)) :=
    ∑ q, (Fintype.card Q : ℝ)⁻¹ * rectLoss X (M q) (@grp N (Q → S) i S _ Q id T q)
  have hc : gridEvalCost (fun _ => (Fintype.card Q : ℝ)⁻¹) M X T = Cost f₀ :=
    gridEvalCost_eq_pointLoss _ M X T
  calc
    _ = Cost ft := grid_uniform_expect_sum _
    _ = Cost f₀ := congrArg Cost (Subsingleton.elim _ _)
    _ = _ := hc.symm

set_option maxHeartbeats 700000 in
-- Combine the true conditional axis and pair lifts, variation, and the optimizer.
open scoped Classical in
theorem grid_table_square
    (hm : 0 < m) (base : F) {C : Set (F → S)}
    {α : ℝ} (hα : 0 ≤ α) (hsmall : 64 * (m : ℝ) * α ≤ 1)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (A : Fin m → Point m F → G → Matrix N N ℂ) (hA : ∀ i q, IsPOVM (A i q))
    (word : Fin m → Point m F → G → F → S) (hw : ∀ i q g, word i q g ∈ C)
    (U : OrderedPoints m F → (S × S) → Matrix N N ℂ) (hU : ∀ t, IsPOVM (U t))
    (B : Point m F → S → Matrix N N ℂ) (hB : ∀ q, IsPOVM (B q))
    {X : Matrix N N ℂ} (hX : X.PosSemidef) :
    let δa := 𝔼 t : AxisSingle m F, rectLoss X (axisEvaluationMeasurement base A word t) (B t.2)
    let δp := 𝔼 t : HiddenPair (Point m F), rectLoss X (gridPairEvaluation U t) (B (hiddenTested t))
    ∃ T : (Point m F → S) → Matrix N N ℂ, IsPOVM T ∧
      (𝔼 t : AxisSingle m F,
        rectLoss X (axisEvaluationMeasurement base A word t) (grp id T t.2)) ≤
        (2 : ℝ) ^ 130 * ((m : ℝ) * δa + δp) := by
  let dN₀ : DecidableEq N := ‹DecidableEq N›
  let : DecidableEq N := fun a b => Classical.propDecidable (a = b)
  have hdN : dN₀ = ‹DecidableEq N› := Subsingleton.elim _ _
  have hA (i q) : IsPOVM (A i q) :=
    hdN ▸ (show @IsPOVM N dN₀ G _ (A i q) from hA i q)
  have hU (t) : IsPOVM (U t) :=
    hdN ▸ (show @IsPOVM N dN₀ (S × S) _ (U t) from hU t)
  have hB (q) : IsPOVM (B q) :=
    hdN ▸ (show @IsPOVM N dN₀ S _ (B q) from hB q)
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
  let AX := axisEvaluationMeasurement base A word
  let M := gridAxisAverage AX
  let V (i : Fin m) (q : Point m F) := naimarkV (A i q)
  let VA (t : AxisSingle m F) := V t.1 (axisKey base t.1 t.2)
  let lab (t : AxisSingle m F) (g : G) := word t.1 (axisKey base t.1 t.2) g (t.2 t.1)
  let VAword (i : Fin m) (q : Point m F) (j : N × G) := word i q j.2
  let VP (t : OrderedPoints m F) := naimarkV (U t)
  let f (_ : OrderedPoints m F) (s : S × S) := s.1
  let g (_ : OrderedPoints m F) (s : S × S) := s.2
  let p (_ : Point m F) := (Fintype.card (Point m F) : ℝ)⁻¹
  let da := 𝔼 q, rectLoss X (M q) (B q)
  let dp := 𝔼 t : HiddenPair (Point m F),
    rectLoss (VP t.2 * X)
      (symbolProjector (hiddenLabel (fun t j => f t j.2) (fun t j => g t j.2) t))
      (B (hiddenTested t))
  let ε := (m : ℝ) * da + dp
  let θ := 2 * √ε
  let e := blockDefect p M X
  have hM := gridAxisAverage_povm hm AX
    (fun t => Merge.group_isPOVM (fun x g => word t.1 (axisKey base t.1 t.2) g x)
      (hA _ _) (t.2 t.1))
  have hV (i : Fin m) (q : Point m F) : (V i q)ᴴ * V i q = 1 := (naimark (hA i q)).1
  have hVP (t : OrderedPoints m F) : (VP t)ᴴ * VP t = 1 := (naimark (hU t)).1
  have hpairComp (t : HiddenPair (Point m F)) (a : S) :
      (VP t.2)ᴴ * symbolProjector
        (hiddenLabel (fun t j => f t j.2) (fun t j => g t j.2) t) a * VP t.2 =
        gridPairEvaluation U t a := by
    obtain ⟨b,t⟩ := t
    let k (s : S × S) := if b then s.2 else s.1
    have he : hiddenLabel (fun t j => f t j.2) (fun t j => g t j.2) (b,t) =
        fun (j : N × (S × S)) => k j.2 := by cases b <;> rfl
    change (VP t)ᴴ * symbolProjector _ a * VP t = _
    rw [he, ← grid_groupedE_symbolProjector a k]
    exact groupedE_compress k a (hU t)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨ha, hp, hθlift, hθpair⟩ := grid_concrete_pair_budget VP hVP f g M B hM hB X hm1
  change 0 ≤ da at ha
  change 0 ≤ dp at hp
  have hε : 0 ≤ ε := add_nonneg (mul_nonneg (by positivity) ha) hp
  have hpc : ∑ q, p q = 1 := by simp [p, nsmul_eq_mul, Fintype.card_ne_zero]
  have he := defect_le_twice_axis_error p (fun _ => by positivity) hpc M B hM hB hX
  rw [← grid_uniform_expect_sum] at he
  change e ≤ 2 * da at he
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hme : (m : ℝ) * e ≤ 2 * ε := by
    dsimp [ε]
    nlinarith only [mul_le_mul_of_nonneg_left he hm0, hp]
  have heε : e ≤ 2 * ε := by dsimp [ε]; nlinarith only [he, hp, mul_le_mul_of_nonneg_right hm1 ha]
  have hAxComp (t : AxisSingle m F) (a : S) :
      (VA t)ᴴ * symbolProjector (fun j : N × G => lab t j.2) a * VA t = AX t a := by
    rw [← grid_groupedE_symbolProjector a (lab t)]
    exact groupedE_compress (lab t) a (hA t.1 (axisKey base t.1 t.2))
  have havg (q : Point m F) (a : S) :
      (∑ i : Fin m, ((Fintype.card (Fin m) : ℝ)⁻¹ : ℂ) •
        ((VA (i,q))ᴴ * symbolProjector (fun j : N × G => lab (i,q) j.2) a * VA (i,q))) = M q a := by
    simp only [hAxComp, M, gridAxisAverage, Fintype.card_fin]
  obtain ⟨hAM, hAK⟩ := grid_axis_conditional_budget VA (fun t => hV t.1 _)
    (fun t => symbolProjector (fun j : N × G => lab t j.2))
    (fun t => symbolProjector_hermitian _) (fun t => symbolProjector_idempotent _)
    M hM havg hX.isHermitian
  have hα1 := grid_minor α hα hm hsmall
  have hv {L : Type} [Fintype L] (W : L → Matrix N N ℂ)
      (h1 : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
      (h2 : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :=
    grid_sampler_variation hm base V hV VAword (fun i q j => hw i q j.2)
      VP hVP f g M hM hX.isHermitian hα hα1 hC (θ := θ) (ε := ε) le_rfl hθpair hme hAK hAM W h1 h2
  have hMrs {L : Type} [Fintype L] (J : Matrix N L ℂ) (hJ : Jᴴ * J = 1)
      (Z : Matrix L L ℂ) (hZ : Z.PosDef) (hcap : (X * X - J * (Z * Z) * Jᴴ).PosSemidef) :
      GridResidualM3 p (fun q a => Jᴴ * M q a * J) Z ε :=
    grid_sampler_m3 (B := L) hm base V hV VAword (fun i q j => hw i q j.2)
      VP hVP f g M hM J hJ hX.isHermitian hZ.isHermitian hcap
      hα hα1 hC hsmall (θ := θ) (ε := ε) le_rfl hθpair hme hAK hAM
  obtain ⟨E, hE, heval⟩ := grid_actual_optimized_tables M hM VP hVP
    (fun t j => f t j.2) (fun t j => g t j.2) hX
    (m := m) (α := α) (ε := ε) (θ := θ) (by positivity) hα hε hsmall le_rfl hθlift heε
    (fun W h1 h2 => hv W h1 h2) (fun J hJ Z hZ hcap => hMrs J hJ Z hZ hcap)
  obtain ⟨T, hT, hcost⟩ := grid_realize_table_cost p hpc M hX E hE
  have hT' : @IsPOVM N dN₀ _ _ T := povm_decidable_transport T hT
  refine ⟨T, hT', ?_⟩
  have hda : da = 𝔼 t : AxisSingle m F, rectLoss X (AX t) (B t.2) :=
    grid_axis_average_loss hm AX X B
  have hdp : dp = 𝔼 t : HiddenPair (Point m F),
      rectLoss X (gridPairEvaluation U t) (B (hiddenTested t)) := by
    apply expect_congr rfl
    intro t _
    rw [grid_rectLoss_isometry _ (hVP _)]
    congr 1
    exact funext (hpairComp t)
  have hbound : gridEvalCost p M X T ≤ (2 : ℝ) ^ 130 * ε := hcost.le.trans heval
  have hpoint' :
      (𝔼 q, rectLoss X (M q) (grp id T q)) ≤ (2 : ℝ) ^ 130 * ε :=
    (grid_uniform_groupEval_eq M X T).le.trans hbound
  have haxis' :
      (𝔼 t : AxisSingle m F, rectLoss X (AX t) (grp id T t.2)) ≤ (2 : ℝ) ^ 130 * ε :=
    (grid_axis_average_loss hm AX X (fun q => grp id T q)).ge.trans hpoint'
  change (𝔼 t : AxisSingle m F, rectLoss X (AX t) (grp id T t.2)) ≤
    (2 : ℝ) ^ 130 *
      ((m : ℝ) * (𝔼 t : AxisSingle m F, rectLoss X (AX t) (B t.2)) +
        𝔼 t : HiddenPair (Point m F), rectLoss X (gridPairEvaluation U t) (B (hiddenTested t)))
  exact haxis'.trans (congrArg ((2 : ℝ) ^ 130 * ·)
    (congrArg₂ (fun a b : ℝ => (m : ℝ) * a + b) hda hdp)).le

end Papers.LowTotalDegree.Grid
