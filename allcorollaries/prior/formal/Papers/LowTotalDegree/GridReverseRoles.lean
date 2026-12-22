module

public import Papers.LowTotalDegree.GridStrategyLaw
public import Papers.LowTotalDegree.StrategyDistance
import Mathlib.Tactic

/-! The same projective pair controls the reversed tensor-code experiments. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison MixedRounding StrategyMatrix
open _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators

variable {F S N H I L G : Type} [Fintype F] [Nonempty F] [Fintype S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H] [Fintype I]
  [Fintype L] [Fintype G] {m : ℕ}

omit [DecidableEq S] [DecidableEq N] [DecidableEq H] in
theorem grid_lossSum_reverse (Z : I → Matrix N H ℂ) (A : S → Matrix N N ℂ)
    (B : S → Matrix H H ℂ) : lossSum Z A B = lossSum (fun j => (Z j)ᴴ) B A := by
  refine sum_congr rfl fun j _ => ?_
  change rectLoss (Z j) A B = rectLoss (Z j)ᴴ B A
  simp only [rectLoss, Matrix.conjTranspose_conjTranspose]
  rw [trace_mul_comm (Z j)ᴴ (Z j)]
  congr 1
  exact sum_congr rfl fun a _ => congrArg Complex.re (by
    calc
      _ = ((A a * Z j) * (B a * (Z j)ᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc])

omit [DecidableEq S] in
theorem grid_lossSum_chain (Z : I → Matrix N H ℂ)
    {A P : S → Matrix N N ℂ} {B Q : S → Matrix H H ℂ}
    (hA : IsPOVM A) (hP : IsPOVM P) (hB : IsPOVM B) (hQ : IsPOVM Q) :
    lossSum Z A Q ≤ 3 * (lossSum Z A B + lossSum Z P B + lossSum Z P Q) := by
  simp only [lossSum, ← sum_add_distrib, Finset.mul_sum]
  exact sum_le_sum fun j _ => rect_chain3 (Z j) hA hB hP hQ

omit [DecidableEq S] in
theorem grid_expect_loss_chain {J : Type} [Fintype J] (Z : I → Matrix N H ℂ)
    {A P : J → S → Matrix N N ℂ} {B Q : J → S → Matrix H H ℂ}
    (hA : ∀ t, IsPOVM (A t)) (hP : ∀ t, IsPOVM (P t))
    (hB : ∀ t, IsPOVM (B t)) (hQ : ∀ t, IsPOVM (Q t)) :
    (𝔼 t, lossSum Z (A t) (Q t)) ≤ 3 * ((𝔼 t, lossSum Z (A t) (B t)) +
      (𝔼 t, lossSum Z (P t) (B t)) + (𝔼 t, lossSum Z (P t) (Q t))) := by
  simp only [mul_expect, ← expect_add_distrib]
  exact expect_le_expect fun t _ => grid_lossSum_chain Z (hA t) (hP t) (hB t) (hQ t)

set_option maxHeartbeats 400000 in
-- Chain opposite-side comparisons and apply the whole-axis conversion once.
theorem grid_reversed_roles (hm : 0 < m) (base : F) {C : Set (F → S)}
    (hsep : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → (1 : ℝ) / 2 ≤ distance f g)
    (word : Fin m → Point m F → G → F → S) (hword : ∀ i q g, word i q g ∈ C)
    (ev : L → Point m F → S) (hev : ∀ l, IsTensorWord C (ev l))
    (Z : I → Matrix N H ℂ)
    {A : Point m F → S → Matrix N N ℂ} {B : Point m F → S → Matrix H H ℂ}
    {P : L → Matrix N N ℂ} {Q : L → Matrix H H ℂ}
    {U : Fin m → Point m F → G → Matrix H H ℂ}
    (hA : ∀ q, IsPOVM (A q)) (hB : ∀ q, IsPOVM (B q)) (hP : IsPOVM P) (hQ : IsPOVM Q)
    (hU : ∀ i q, IsPOVM (U i q)) {η σ r : ℝ}
    (hpoint : (𝔼 q, lossSum Z (grp ev P q) (B q)) ≤ η)
    (htable : lossSum Z P Q ≤ η)
    (hsync : (𝔼 q, lossSum Z (A q) (B q)) ≤ σ)
    (haxis : (𝔼 t : AxisSingle m F,
      lossSum Z (A t.2) (axisEvaluationMeasurement base U word t)) ≤ r) :
    (𝔼 q, lossSum Z (A q) (grp ev Q q)) ≤ 3 * (σ + 2 * η) ∧
      wholeAxisLoss base U word ev (fun j => (Z j)ᴴ) P ≤ 6 * (r + 3 * (σ + 2 * η) + η) := by
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
  let PP q := grp ev P q
  let QQ q := grp ev Q q
  let UA := axisEvaluationMeasurement base U word
  have hp q : IsPOVM (PP q) := Merge.group_isPOVM (fun x l => ev l x) hP q
  have hq q : IsPOVM (QQ q) := Merge.group_isPOVM (fun x l => ev l x) hQ q
  have hu (t : AxisSingle m F) : IsPOVM (UA t) :=
    Merge.group_isPOVM (fun x g => word t.1 (axisKey base t.1 t.2) g x) (hU _ _) (t.2 t.1)
  have htab : (𝔼 q, lossSum Z (PP q) (QQ q)) ≤ η := by
    refine le_trans ?_ htable
    rw [grid_uniform_expect_sum]
    exact grid_avg_group_le_mixed _ (fun _ => by positivity)
      (by simp [nsmul_eq_mul, Fintype.card_ne_zero]) id ev Z hP hQ
  change (𝔼 q, lossSum Z (PP q) (B q)) ≤ η at hpoint
  change (𝔼 t : AxisSingle m F, lossSum Z (A t.2) (UA t)) ≤ r at haxis
  have hrev₀ := grid_expect_loss_chain Z hA hp hB hq
  have hrev : (𝔼 q, lossSum Z (A q) (QQ q)) ≤ 3 * (σ + 2 * η) := by linarith
  refine ⟨hrev, ?_⟩
  have hrev₁ := grid_expect_loss_chain Z
    (fun (t : AxisSingle m F) => hp t.2) (fun t => hA t.2) (fun t => hq t.2) hu
  have hmarg (f : Point m F → ℝ) : (𝔼 t : AxisSingle m F, f t.2) = 𝔼 q, f q := by
    rw [Fintype.expect_prod_type]
    change (𝔼 _i : Fin m, 𝔼 q, f q) = _
    exact Fintype.expect_const _
  rw [hmarg (fun q => lossSum Z (PP q) (QQ q)), hmarg (fun q => lossSum Z (A q) (QQ q))] at hrev₁
  have hwhole := whole_axis_le_doubled base hsep U hU word hword ev hev (fun j => (Z j)ᴴ) hP
  rw [axisPointWeight_expect] at hwhole
  have hswap (t : AxisSingle m F) :
      lossSum (fun j => (Z j)ᴴ) (UA t) (PP t.2) = lossSum Z (PP t.2) (UA t) :=
    (grid_lossSum_reverse Z (PP t.2) (UA t)).symm
  change wholeAxisLoss base U word ev (fun j => (Z j)ᴴ) P ≤
    2 * (𝔼 t : AxisSingle m F, lossSum (fun j => (Z j)ᴴ) (UA t) (PP t.2)) at hwhole
  simp only [hswap] at hwhole
  linarith

/-- The verifier's random reversal keeps the ordered pair uniform for
each value of the hidden slot. -/
theorem grid_jnvwy_reversal_law {X : Type} [Fintype X] (E : HiddenPair X → ℝ) :
    (𝔼 b : Bool, 𝔼 t : X × X, E (b, if b then t.swap else t)) =
      𝔼 t : HiddenPair X, E t := by
  rw [Fintype.expect_prod_type]
  refine expect_congr rfl fun b _ => ?_
  cases b
  · rfl
  · simp only [↓reduceIte, Fintype.expect_prod_type, Prod.swap_prod_mk]
    exact expect_comm univ univ (fun y x => E (true, (x,y)))

/-- Even when the points coincide, the symbol checked by the original
subcube sampler is exactly the symbol in the selected ordered slot. -/
theorem grid_jnvwy_checked_point {X : Type} (b : Bool) (t : X × X) :
    hiddenTested (b, if b then t.swap else t) = t.1 := by
  cases b <;> rfl

/-- With actual branch weights, all excluded rejection probabilities
have one nonnegative contribution. -/
theorem grid_branch_budgets {k δ a a' p s rest : ℝ} (hk : 0 < k)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hp : 0 ≤ p) (hs : 0 ≤ s) (hr : 0 ≤ rest)
    (hδ : δ = a / 6 + a' / 6 + p / (6 * k) + s / 9 + rest) :
    k * a + p ≤ 6 * k * δ ∧ a' ≤ 6 * δ ∧ s ≤ 9 * δ := by
  have hpk : 0 ≤ p / (6 * k) := by positivity
  have hb : a / 6 + p / (6 * k) ≤ δ := by linarith
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 6 * k by positivity)
  constructor
  · convert hb' using 1
    field_simp
  · constructor <;> linarith

end Papers.LowTotalDegree.Grid
