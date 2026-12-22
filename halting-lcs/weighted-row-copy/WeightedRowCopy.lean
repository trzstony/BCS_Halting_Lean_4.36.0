import Papers.LowTotalDegree.BCSHalting.BaseGameCompleteness
import Papers.LowTotalDegree.BCSHalting.OutcomeRelabel

/-! Same-state averaging over visible copies of one row. The conditional
slot distribution is unchanged within a fiber; widths may vary by row. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder Kronecker

namespace HaltingLCS.WeightedRowCopy

open Finset Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting

noncomputable section

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V]

abbrev Occurrence (n : X → ℕ) := Σ x : X, Fin (n x)

def copied (D : BaseGame.Layout X V) (n : X → ℕ) :
    BaseGame.Layout (Occurrence n) V where
  support z := D.support z.1
  rhs z := D.rhs z.1
  nonempty z := D.nonempty z.1

theorem copied_accept (D : BaseGame.Layout X V) (n : X → ℕ)
    (z : Occurrence n) (j : V) (a : V → Bool) (b : Bool) :
    BaseGame.accept (copied D n) z j a b = BaseGame.accept D z.1 j a b := rfl

def slot (D : BaseGame.Layout X V) (x : X) (j : V) : ℝ :=
  if j ∈ D.support x then ((D.support x).card : ℝ)⁻¹ else 0

theorem slot_nonneg (D : BaseGame.Layout X V) (x : X) (j : V) :
    0 ≤ slot D x j := by unfold slot; split <;> positivity

theorem slot_normalized (D : BaseGame.Layout X V) (x : X) :
    ∑ j, slot D x j = 1 := by
  classical
  have hp : (0 : ℝ) < (D.support x).card := by
    exact_mod_cast (D.nonempty x).card_pos
  simp only [slot, ← Finset.sum_filter]
  rw [show (univ.filter (fun j => j ∈ D.support x)) =
    D.support x by ext; simp, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hp.ne'

def weighted (D : BaseGame.Layout X V) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hpn : ∑ x, p x = 1) : Game X V (V → Bool) Bool where
  questionWeight x j := p x * slot D x j
  weight_nonneg x j := mul_nonneg (hp x) (slot_nonneg D x j)
  weight_normalized := by simp_rw [← Finset.mul_sum, slot_normalized, mul_one]; exact hpn
  predicate := BaseGame.accept D

theorem copied_mass [Nonempty X] (D : BaseGame.Layout X V) (n : X → ℕ)
    [Nonempty (Occurrence n)] (z : Occurrence n) (j : V) :
    (BaseGame.game (copied D n)).questionWeight z j =
      ((Fintype.card (Occurrence n) : ℝ)⁻¹) * slot D z.1 j := by
  change (BaseGame.mass (copied D n) z j : ℝ) = _
  rw [BaseGame.mass_real]
  by_cases h : j ∈ D.support z.1
  · simp [copied, slot, h, _root_.mul_inv_rev, mul_comm]
  · simp [copied, slot, h]

variable {A B I d : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype d]
  [DecidableEq d]

def averagePOVM (hI : 0 < Fintype.card I) (M : I → POVM A d) : POVM A d where
  effect a := ((Fintype.card I : ℝ)⁻¹) • ∑ i, (M i).effect a
  positive a := (Matrix.posSemidef_sum _ (fun i _ => (M i).positive a)).smul (by positivity)
  complete := by
    have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [(M _).complete, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hcard, one_smul]

variable {Y : Type} [Fintype Y] {n : X → ℕ}
  {G : Game X Y A B} {G' : Game (Occurrence n) Y A B}

/-- Bob, both local spaces, and the physical state are retained. -/
def averageStrategy (hn : ∀ x, 0 < n x) (S : Strategy G') : Strategy G where
  Alice := S.Alice
  Bob := S.Bob
  alice_fintype := S.alice_fintype
  bob_fintype := S.bob_fintype
  alice_decidableEq := S.alice_decidableEq
  bob_decidableEq := S.bob_decidableEq
  state := S.state
  aliceMeasurement x := averagePOVM (by simpa using hn x) (fun i => S.aliceMeasurement ⟨x, i⟩)
  bobMeasurement := S.bobMeasurement

def reject {Q : Type} [Fintype Q] {H : Game Q Y A B} (S : Strategy H)
    (x : Q) (y : Y) : ℝ :=
  ∑ a : A, ∑ b : B, if H.predicate x y a b = true then 0 else S.outcomeProbability x y a b

theorem reject_nonneg {Q : Type} [Fintype Q] {H : Game Q Y A B}
    (S : Strategy H) (x : Q) (y : Y) : 0 ≤ reject S x y :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split
    · exact le_refl 0
    · exact S.outcomeProbability_nonneg x y a b

theorem loss_eq {Q : Type} [Fintype Q] {H : Game Q Y A B} (S : Strategy H) :
    1 - S.winProbability = ∑ x : Q, ∑ y : Y, H.questionWeight x y * reject S x y := by
  have h (x : Q) (y : Y) :
      (∑ a : A, ∑ b : B, if H.predicate x y a b = true then
        S.outcomeProbability x y a b else 0) + reject S x y = 1 := by
    rw [reject, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    have hp (a : A) (b : B) :
        (if H.predicate x y a b = true then S.outcomeProbability x y a b else 0) +
        (if H.predicate x y a b = true then 0 else S.outcomeProbability x y a b) =
        S.outcomeProbability x y a b := by split <;> simp
    simp only [hp, S.outcomeProbability_normalized]
  rw [sub_eq_iff_eq_add, add_comm]
  unfold Strategy.winProbability
  symm
  simp_rw [← Finset.sum_add_distrib, ← mul_add, h, mul_one]
  exact H.weight_normalized

theorem outcome_average (hn : ∀ x, 0 < n x) (S : Strategy G')
    (x : X) (y : Y) (a : A) (b : B) :
    (averageStrategy (G := G) hn S).outcomeProbability x y a b =
      (n x : ℝ)⁻¹ * ∑ i : Fin (n x), S.outcomeProbability ⟨x, i⟩ y a b := by
  have hEq :
      (averageStrategy (G := G) hn S).jointEffect x y a b =
        (n x : ℝ)⁻¹ • ∑ i : Fin (n x), S.jointEffect ⟨x, i⟩ y a b := by
    change (((Fintype.card (Fin (n x)) : ℝ)⁻¹ •
      ∑ i : Fin (n x), (S.aliceMeasurement ⟨x, i⟩).effect a) ⊗ₖ
      (S.bobMeasurement y).effect b) = _
    rw [Fintype.card_fin, Matrix.smul_kronecker, OutcomeRelabel.sum_kronecker_left]
    rfl
  change (Matrix.trace (S.state.matrix *
    (show Matrix (S.Alice × S.Bob) (S.Alice × S.Bob) ℂ from
      (averageStrategy (G := G) hn S).jointEffect x y a b))).re = _
  rw [hEq, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, Strategy.outcomeProbability]

theorem reject_average (hn : ∀ x, 0 < n x) (S : Strategy G')
    (hP : ∀ z j a b, G'.predicate z j a b = G.predicate z.1 j a b) (x : X) (y : Y) :
    reject (averageStrategy (G := G) hn S) x y =
      (n x : ℝ)⁻¹ * ∑ i : Fin (n x), reject S ⟨x, i⟩ y := by
  unfold reject
  let c : ℝ := (n x : ℝ)⁻¹
  have ha (a : A) (b : B) :
      (if G.predicate x y a b = true then 0 else
        c * ∑ i : Fin (n x), S.outcomeProbability ⟨x, i⟩ y a b) =
      ∑ i : Fin (n x), c *
        (if G.predicate x y a b = true then 0 else S.outcomeProbability ⟨x, i⟩ y a b) := by
    split <;> simp [Finset.mul_sum]
  change (∑ a : A, ∑ b : B, if G.predicate x y a b = true then 0 else
    (averageStrategy (G := G) hn S).outcomeProbability x y a b) =
    c * ∑ i : Fin (n x), ∑ a : A, ∑ b : B,
      if G'.predicate ⟨x, i⟩ y a b = true then 0 else S.outcomeProbability ⟨x, i⟩ y a b
  have he :
      (∑ a : A, ∑ b : B, if G.predicate x y a b = true then 0 else
          (averageStrategy (G := G) hn S).outcomeProbability x y a b) =
      ∑ a : A, ∑ b : B, ∑ i : Fin (n x), c *
        (if G.predicate x y a b = true then 0 else S.outcomeProbability ⟨x, i⟩ y a b) := by
    simp only [outcome_average]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ha a b
  rw [he]
  simp only [hP, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (univ : Finset B)) (t := (univ : Finset (Fin (n x))))]
  rw [Finset.sum_comm (s := (univ : Finset A)) (t := (univ : Finset (Fin (n x))))]

/-- The slot law is independent of the name of the copy. -/
theorem strategy_loss_domination {D : BaseGame.Layout X V} {n : X → ℕ}
    [Nonempty X] [Nonempty (Occurrence n)] {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hpn : ∑ x, p x = 1)
    (hn : ∀ x, 0 < n x) (c : ℝ)
    (hdom : ∀ x, c * p x ≤ (n x : ℝ) / Fintype.card (Occurrence n))
    (S : Strategy (BaseGame.game (copied D n))) :
    c * (1 - (averageStrategy (G := weighted D p hp hpn) hn S).winProbability) ≤
      1 - S.winProbability := by
  rw [loss_eq, loss_eq, Fintype.sum_sigma]
  simp only [copied_mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_comm (s := (univ : Finset (Fin (n x))))]
  apply Finset.sum_le_sum
  intro j _
  change c * (p x * slot D x j * reject (averageStrategy (G := weighted D p hp hpn) hn S) x j) ≤ _
  rw [reject_average (G := weighted D p hp hpn) hn S (copied_accept D n)]
  rw [← Finset.mul_sum]
  have hnx : (n x : ℝ) ≠ 0 := by exact_mod_cast (hn x).ne'
  have hc : c * p x * (n x : ℝ)⁻¹ ≤ (Fintype.card (Occurrence n) : ℝ)⁻¹ := by
    have h := mul_le_mul_of_nonneg_right (hdom x) (inv_nonneg.mpr (by positivity : 0 ≤ (n x : ℝ)))
    convert h using 1
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hnx, one_mul]
  calc
    c * (p x * slot D x j * ((n x : ℝ)⁻¹ * ∑ i : Fin (n x), reject S ⟨x, i⟩ j)) =
      (c * p x * (n x : ℝ)⁻¹) * (slot D x j * ∑ i : Fin (n x), reject S ⟨x, i⟩ j) := by ring
    _ ≤ (Fintype.card (Occurrence n) : ℝ)⁻¹ *
      (slot D x j * ∑ i : Fin (n x), reject S ⟨x, i⟩ j) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (slot_nonneg D x j)
        (Finset.sum_nonneg fun i _ => reject_nonneg S ⟨x, i⟩ j))
    _ = _ := by ring

/-- No assumption that the supremal strategy is attained. -/
theorem value_gap {D : BaseGame.Layout X V} {n : X → ℕ}
    [Nonempty X] [Nonempty (Occurrence n)] {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hpn : ∑ x, p x = 1) (hn : ∀ x, 0 < n x)
    {c g : ℝ} (hc : 0 ≤ c) (hcg : c * g ≤ 1)
    (hdom : ∀ x, c * p x ≤ (n x : ℝ) / Fintype.card (Occurrence n))
    (hgap : entangledValue (weighted D p hp hpn) ≤ 1 - g) :
    entangledValue (BaseGame.game (copied D n)) ≤ 1 - c * g := by
  unfold entangledValue
  by_cases hne : (Set.range (Strategy.winProbability
    (G := BaseGame.game (copied D n)))).Nonempty
  · apply csSup_le hne
    rintro _ ⟨S, rfl⟩
    have hA : (averageStrategy (G := weighted D p hp hpn) hn S).winProbability ≤ 1 - g :=
      (le_csSup (winProbabilities_bddAbove _) ⟨_, rfl⟩).trans hgap
    have h1 := strategy_loss_domination hp hpn hn c hdom S
    have h2 : c * g ≤ c * (1 - (averageStrategy (G := weighted D p hp hpn) hn S).winProbability) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    linarith only [h2.trans h1]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    linarith

def operatorSolution {D : BaseGame.Layout X V} {n : X → ℕ} {dim : ℕ}
    (S : BaseGame.OperatorSolution D dim) :
    BaseGame.OperatorSolution (copied D n) dim where
  reflection := S.reflection
  selfAdjoint := S.selfAdjoint
  involutive := S.involutive
  rowCommute z := S.rowCommute z.1
  rowProduct z := S.rowProduct z.1

end

end HaltingLCS.WeightedRowCopy
