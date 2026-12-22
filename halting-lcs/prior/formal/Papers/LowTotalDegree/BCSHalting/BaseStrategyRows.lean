module

public import Papers.LowTotalDegree.BCSHalting.BaseGameCompleteness
public import Papers.LowTotalDegree.BCSHalting.ComparisonBitReadout
import Mathlib.Tactic

/-! Convert a base-game strategy to exact legal projective measurements.
Extract all row reflections, their exact signed product, and the
incidence-by-incidence consistency bound from the verified score. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseStrategyRows

open Finset Matrix QuantumParallelRepetition BaseGame BaseSpectral ProjectiveLegalRows
open ComparisonOperatorCauchy
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] [Nonempty X]
variable (D : Layout X V)

def defaultAnswer (x : X) (j : V) : Bool :=
  if j = (D.nonempty x).choose then D.rhs x else false

omit [Fintype X] [Fintype V] [Nonempty X] in
theorem defaultAnswer_legal (x : X) : legal D x (defaultAnswer D x) := by
  let j := (D.nonempty x).choose
  have hj : j ∈ D.support x := (D.nonempty x).choose_spec
  refine ⟨fun k hk => ?_, ?_⟩
  · have hne : k ≠ j := fun e => hk (e.symm ▸ hj)
    exact ite_eq_right hne
  · rw [Finset.prod_eq_single_of_mem j hj]
    · simp [defaultAnswer, j]
    · intro k _ hk
      simp [defaultAnswer, show k ≠ (D.nonempty x).choose from hk, intSign]

def repair (x : X) (a : V → Bool) : V → Bool :=
  if legal D x a then a else defaultAnswer D x

omit [Fintype X] [Nonempty X] in
theorem repair_legal (x : X) (a : V → Bool) : legal D x (repair D x a) := by
  unfold repair
  split
  · assumption
  · exact defaultAnswer_legal D x

/-- Every mixed-state strategy can be replaced, without reducing its score,
by one whose measurements are projective and whose row outcomes are
operator-level legal even outside the state support. -/
theorem exists_legal_projective (S : Strategy (game D)) :
    ∃ T : Strategy (game D), GameDilation.IsProjective T ∧
      (∀ x a, ¬ legal D x a → (T.aliceMeasurement x).effect a = 0) ∧
      S.winProbability ≤ T.winProbability := by
  apply ProjectiveLegalRows.exists_legal_projective_win_ge S (fun _ => false) false
    (legal D) (repair D) (repair_legal D)
  intro x j a b _ h
  have hl : legal D x a := (of_decide_eq_true h).2.1
  rwa [repair, ite_eq_left hl]

def rejected (S : Strategy (game D)) (x : X) (j : V) : ℝ :=
  ∑ a, ∑ b, if accept D x j a b then 0 else S.outcomeProbability x j a b

def mismatched (S : Strategy (game D)) (x : X) (j : V) : ℝ :=
  ∑ a, ∑ b, if a j = b then 0 else S.outcomeProbability x j a b

theorem mismatch_le_rejected (S : Strategy (game D)) (x : X) (j : V) :
    mismatched D S x j ≤ rejected D S x j := by
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases h : a j = b
  · simp only [ite_eq_left h]
    split
    · rfl
    · exact S.outcomeProbability_nonneg _ _ _ _
  · have he : accept D x j a b = false := by
      rw [accept, decide_eq_false_iff_not]
      exact fun hh => h hh.2.2
    simp only [ite_eq_right h, he, Bool.false_eq_true, ite_false, le_rfl]

theorem rejected_nonneg (S : Strategy (game D)) (x : X) (j : V) : 0 ≤ rejected D S x j := by
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split
  · rfl
  · exact S.outcomeProbability_nonneg _ _ _ _

theorem rejected_sum (S : Strategy (game D)) :
    (∑ x, ∑ j, (game D).questionWeight x j * rejected D S x j) = 1 - S.winProbability := by
  apply eq_sub_of_add_eq
  unfold Strategy.winProbability
  simp only [← Finset.sum_add_distrib, ← mul_add]
  rw [← (game D).weight_normalized]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  have hh : rejected D S x j +
      (∑ a, ∑ b, if (game D).predicate x j a b = true then
        S.outcomeProbability x j a b else 0) = 1 := by
    simp only [rejected, ← Finset.sum_add_distrib]
    rw [← S.outcomeProbability_normalized x j]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change (if accept D x j a b then 0 else S.outcomeProbability x j a b) +
      (if accept D x j a b then S.outcomeProbability x j a b else 0) = _
    split <;> simp
  rw [hh, mul_one]

/-- Any supported incidence's bit disagreement is at most total rejection
divided by that incidence's exact sampling probability. -/
theorem mismatch_incidence (S : Strategy (game D)) (x : X) (j : V)
    (hp : 0 < (game D).questionWeight x j) :
    mismatched D S x j ≤ (1 - S.winProbability) / (game D).questionWeight x j := by
  apply (le_div_iff₀ hp).2
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left (mismatch_le_rejected D S x j) hp.le).trans
  rw [← rejected_sum]
  apply (Finset.single_le_sum (f := fun k => (game D).questionWeight x k * rejected D S x k)
    (fun k _ => mul_nonneg ((game D).weight_nonneg x k) (rejected_nonneg D S x k))
    (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg ((game D).weight_nonneg z k) (rejected_nonneg D S z k)) (Finset.mem_univ x)

def aliceObs (S : Strategy (game D)) (x : X) (j : V) : Matrix S.Alice S.Alice ℂ :=
  observe (S.aliceMeasurement x) (fun a => sign (a j))

def bobObs (S : Strategy (game D)) (j : V) : Matrix S.Bob S.Bob ℂ :=
  observe (S.bobMeasurement j) sign

private theorem sign_star (b : Bool) : star (sign b) = sign b := by
  cases b <;> norm_num [sign]

private theorem sign_square (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

theorem aliceObs_selfAdjoint (S : Strategy (game D)) (x : X) (j : V) :
    (aliceObs D S x j).IsHermitian :=
  observe_hermitian _ _ (fun a => sign_star (a j))

theorem bobObs_selfAdjoint (S : Strategy (game D)) (j : V) :
    (bobObs D S j).IsHermitian :=
  observe_hermitian _ _ sign_star

theorem aliceObs_involutive (S : Strategy (game D)) (hS : GameDilation.IsProjective S)
    (x : X) (j : V) : aliceObs D S x j * aliceObs D S x j = 1 :=
  observe_square _ (hS.1 x) _ (fun a => sign_square (a j))

theorem bobObs_involutive (S : Strategy (game D)) (hS : GameDilation.IsProjective S)
    (j : V) : bobObs D S j * bobObs D S j = 1 :=
  observe_square _ (hS.2 j) _ sign_square

theorem aliceObs_commute (S : Strategy (game D)) (hS : GameDilation.IsProjective S)
    (x : X) (j k : V) : Commute (aliceObs D S x j) (aliceObs D S x k) :=
  observe_commute _ (hS.1 x) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem aliceObs_row_prod (S : Strategy (game D)) (hS : GameDilation.IsProjective S)
    (x : X) (s : Finset V) :
    s.noncommProd (aliceObs D S x) (fun j _ k _ _ => aliceObs_commute D S hS x j k) =
      observe (S.aliceMeasurement x) (fun a => ∏ j ∈ s, sign (a j)) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.noncommProd_empty, Finset.prod_empty, observe, one_smul]
    exact (S.aliceMeasurement x).complete.symm
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, ih, aliceObs, observe_mul _ (hS.1 x)]
    simp only [Finset.prod_insert hj]

theorem aliceObs_row_relation (S : Strategy (game D)) (hS : GameDilation.IsProjective S)
    (hlegal : ∀ x a, ¬ legal D x a → (S.aliceMeasurement x).effect a = 0) (x : X) :
    (D.support x).noncommProd (aliceObs D S x) (fun j _ k _ _ =>
      aliceObs_commute D S hS x j k) = sign (D.rhs x) • 1 := by
  rw [aliceObs_row_prod D S hS, observe, ← (S.aliceMeasurement x).complete, smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : legal D x a
  · have hh : (∏ j ∈ D.support x, sign (a j)) = sign (D.rhs x) := by
      simp_rw [← intSign_cast, ← Int.cast_prod]
      exact_mod_cast h.2
    rw [hh]
  · rw [hlegal x a h, smul_zero, smul_zero]

theorem incidence_correlation (S : Strategy (game D)) (x : X) (j : V) :
    expect S.state (aliceObs D S x j ⊗ₖ bobObs D S j) = 1 - 2 * mismatched D S x j := by
  have hs (b : Bool) : sign b = (signBit b : ℂ) := by cases b <;> norm_num [sign, signBit]
  have hs' : sign = fun b => (signBit b : ℂ) := funext hs
  simpa only [aliceObs, bobObs, hs', mismatched, id_eq] using
    expect_sign_eq_one_sub_twice_mismatch S x j (fun a => a j) id

end Papers.LowTotalDegree.BCSHalting.BaseStrategyRows
