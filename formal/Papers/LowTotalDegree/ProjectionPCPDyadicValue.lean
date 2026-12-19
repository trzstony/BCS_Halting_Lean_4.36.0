module

public import Papers.LowTotalDegree.ProjectionPCPDyadicGame
public import Papers.LowTotalDegree.ProjectionPCPShortExplicitPerfect
import Mathlib.Tactic

/-! Exact strategy reweighting between the rational question law and its
dyadic version. No measurements, question names, answers or state change. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPDyadicValue

open Finset QuantumParallelRepetition QuantumParallelRepetition.Pinsker
open ProjectionPCPDyadicGame ProjectionPCPShortExplicitPerfect
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G H : Game X Y A B}

def sameStrategy (S : Strategy G) : Strategy H where
  Alice := S.Alice
  Bob := S.Bob
  alice_fintype := S.alice_fintype
  bob_fintype := S.bob_fintype
  alice_decidableEq := S.alice_decidableEq
  bob_decidableEq := S.bob_decidableEq
  state := S.state
  aliceMeasurement := S.aliceMeasurement
  bobMeasurement := S.bobMeasurement

def acceptAt (S : Strategy G) (z : X × Y) : ℝ :=
  ∑ a : A, ∑ b : B,
    if G.predicate z.1 z.2 a b = true then S.outcomeProbability z.1 z.2 a b else 0

theorem acceptAt_nonneg (S : Strategy G) (z : X × Y) : 0 ≤ acceptAt S z := by
  unfold acceptAt
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro b _
  split
  · exact S.outcomeProbability_nonneg z.1 z.2 a b
  · exact le_rfl

theorem acceptAt_le_one (S : Strategy G) (z : X × Y) : acceptAt S z ≤ 1 := by
  unfold acceptAt
  rw [← S.outcomeProbability_normalized z.1 z.2]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  split
  · exact le_rfl
  · exact S.outcomeProbability_nonneg z.1 z.2 a b

theorem win_live (S : Strategy G) :
    S.winProbability = ∑ z : Live G, weight G z.val * acceptAt S z.val := by
  change (∑ x, ∑ y, weight G (x,y) * acceptAt S (x,y)) = _
  calc
    _ = ∑ z : X × Y, weight G z * acceptAt S z :=
      (Fintype.sum_prod_type (fun z => weight G z * acceptAt S z)).symm
    _ = _ := (sum_live G _ (fun z h => by
      rw [le_antisymm (le_of_not_gt h) (G.weight_nonneg z.1 z.2), zero_mul])).symm

theorem perfect_iff (S : Strategy G) :
    S.winProbability = 1 ↔ ∀ z : Live G, acceptAt S z.val = 1 := by
  rw [win_live]
  constructor
  · intro h z
    have hDefect : ∑ z : Live G, weight G z.val * (1 - acceptAt S z.val) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, weight_live_normalized, h, sub_self]
    have hZero := (sum_eq_zero_iff_of_nonneg (fun (z : Live G) _ =>
      mul_nonneg z.property.le (sub_nonneg.mpr (acceptAt_le_one S z.val)))).mp
      hDefect z (mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left z.property.ne')).symm
  · intro h
    simp only [h, mul_one, weight_live_normalized]

variable {b : ℕ} (R : Rounded G b)

theorem deterministic_perfect_iff (a : X → A) (d : Y → B) :
    (deterministic R.game a d).winProbability = 1 ↔
      (deterministic G a d).winProbability = 1 := by
  rw [perfect_iff, perfect_iff]
  constructor
  · intro h z
    exact h ⟨z.val, (R.game_support_iff z.val.1 z.val.2).mpr z.property⟩
  · intro h z
    exact h ⟨z.val, (R.game_support_iff z.val.1 z.val.2).mp z.property⟩

theorem win_rounded (S : Strategy R.game) :
    S.winProbability = ∑ z : Live G, R.probability z * acceptAt (sameStrategy (H := G) S) z.val :=
  R.fullWeight_sum (acceptAt S)

theorem win_rounded_le (S : Strategy R.game) :
    S.winProbability ≤ (sameStrategy (H := G) S).winProbability +
      (Fintype.card (Live G) : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
  let T := sameStrategy (H := G) S
  let p (z : Live G) := weight G z.val
  let q := R.probability
  let f (z : Live G) := acceptAt T z.val
  have hp : ∑ z, p z = 1 := weight_live_normalized G
  have hq : ∑ z, q z = 1 := R.probability_normalized
  have h := expectation_le_add_totalVariation q p f hq hp 1
    (fun z => acceptAt_nonneg T z.val) (fun z => acceptAt_le_one T z.val)
  rw [one_mul, finiteTotalVariation_comm] at h
  have hv : finiteTotalVariation p q ≤
      (Fintype.card (Live G) : ℝ) / ((2 ^ b : ℕ) : ℝ) := R.variation
  rw [win_rounded R, win_live T]
  exact h.trans (add_le_add le_rfl hv)

theorem value_le_half_gap {c : ℝ} (hc : 0 < c)
    (hBits : 2 * (Fintype.card (Live G) : ℝ) / c < ((2 ^ b : ℕ) : ℝ))
    (hSound : entangledValue G ≤ 1 - c) :
    entangledValue R.game ≤ 1 - c / 2 := by
  have hD : 0 < ((2 ^ b : ℕ) : ℝ) := by positivity
  have hTV : (Fintype.card (Live G) : ℝ) / ((2 ^ b : ℕ) : ℝ) < c / 2 := by
    apply (div_lt_iff₀ hD).mpr
    have h := (div_lt_iff₀ hc).mp hBits
    nlinarith only [h]
  unfold entangledValue
  by_cases h : (Set.range (Strategy.winProbability (G := R.game))).Nonempty
  · apply csSup_le h
    rintro _ ⟨S, rfl⟩
    have hA := win_rounded_le R S
    have hB : (sameStrategy (H := G) S).winProbability ≤ entangledValue G :=
      le_csSup (winProbabilities_bddAbove G) ⟨_, rfl⟩
    linarith only [hA, hB, hSound, hTV]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    linarith only [entangledValue_nonneg G, hSound, hc]

/-- Rounded game chosen before learning the perfect-completeness or no-case.
All classical policies keep their exact perfect status. -/
theorem exists_dyadic_policies {c : ℝ} (hc : 0 < c) (L : ℕ)
    (hMass : ∀ z : Live G, 1 ≤ weight G z.val * L) :
    ∃ b, ∃ D : Rounded G b,
      b = Nat.clog 2 (L + ⌈2 * (Fintype.card (Live G) : ℝ) / c⌉₊ + 1) ∧
      (∀ a : X → A, ∀ d : Y → B,
        (deterministic D.game a d).winProbability = 1 ↔
          (deterministic G a d).winProbability = 1) ∧
      (entangledValue G ≤ 1 - c → entangledValue D.game ≤ 1 - c / 2) := by
  obtain ⟨b, ⟨D⟩, hPrec, hb⟩ := exists_rounding_with_gap_precision (c := c) L hMass
  exact ⟨b, D, hb, deterministic_perfect_iff D, value_le_half_gap D hc hPrec⟩

/-- Summing the denominators on the existing support gives a usable bound
on the inverse of every positive rational question mass. -/
def rationalBound (p : X × Y → ℚ) : ℕ :=
  ∑ z : Live G, (p z.val).den

theorem rationalBound_spec (p : X × Y → ℚ)
    (h : ∀ z, weight G z = (p z : ℝ)) (z : Live G) :
    1 ≤ weight G z.val * rationalBound (G := G) p := by
  have hpos : 0 < p z.val := by
    have hz := z.property
    rw [h] at hz
    exact_mod_cast hz
  have hd : (0 : ℝ) < (p z.val).den := by exact_mod_cast (p z.val).pos
  have hnum : (1 : ℝ) ≤ (p z.val).num := by
    have hInt : (1 : ℤ) ≤ (p z.val).num := Rat.num_pos.mpr hpos
    exact_mod_cast hInt
  have hden : ((p z.val).den : ℝ) ≤ (rationalBound (G := G) p : ℝ) := by
    unfold rationalBound
    exact_mod_cast single_le_sum (f := fun z : Live G => (p z.val).den)
      (fun _ _ => Nat.zero_le _) (mem_univ z)
  have hEq : weight G z.val * ((p z.val).den : ℝ) = (p z.val).num := by
    rw [h, Rat.cast_def, div_mul_cancel₀ _ hd.ne']
  exact hnum.trans (hEq.ge.trans (mul_le_mul_of_nonneg_left hden z.property.le))

/-- The exact optional dyadic replacement of a finite rational game.
Positive support and the original projection predicate are unchanged;
the gap transfer requires no hypothesis when constructing the game. -/
theorem exists_for_rational_game (p : X × Y → ℚ)
    (h : ∀ z, weight G z = (p z : ℝ)) {c : ℝ} (hc : 0 < c) :
    ∃ b, ∃ D : Rounded G b,
      b = Nat.clog 2
        (rationalBound (G := G) p + ⌈2 * (Fintype.card (Live G) : ℝ) / c⌉₊ + 1) ∧
      (∀ a : X → A, ∀ d : Y → B,
        (deterministic D.game a d).winProbability = 1 ↔
          (deterministic G a d).winProbability = 1) ∧
      (entangledValue G ≤ 1 - c → entangledValue D.game ≤ 1 - c / 2) :=
  exists_dyadic_policies hc (rationalBound (G := G) p) (rationalBound_spec p h)

end Papers.LowTotalDegree.ProjectionPCPDyadicValue
