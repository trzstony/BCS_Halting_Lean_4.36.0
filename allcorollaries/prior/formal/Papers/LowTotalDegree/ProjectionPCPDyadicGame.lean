module

public import Papers.LowTotalDegree.ProjectionPCPFairCoinRounding
import Mathlib.Tactic

/-! Dyadic weights on exactly the positive visible pairs of a finite game.
The question alphabets and predicate are unchanged. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPDyadicGame

open Finset QuantumParallelRepetition QuantumParallelRepetition.Pinsker
open QuantumParallelRepetition.ClassicalInformation ProjectionPCPFairCoinRounding
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def weight (G : Game X Y A B) (z : X × Y) : ℝ :=
  G.questionWeight z.1 z.2

abbrev Live (G : Game X Y A B) := {z : X × Y // 0 < weight G z}

variable (G : Game X Y A B)

theorem sum_live (f : X × Y → ℝ) (h : ∀ z, ¬0 < weight G z → f z = 0) :
    (∑ z : Live G, f z.val) = ∑ z : X × Y, f z := by
  classical
  let s : Finset (X × Y) := univ.filter (fun z => 0 < weight G z)
  calc
    (∑ z : Live G, f z.val) = ∑ z ∈ s, f z :=
      (sum_subtype s (fun z => by simp [s]) f).symm
    _ = ∑ z : X × Y, f z :=
      sum_subset (filter_subset _ _) fun z _ hz => h z fun hh => hz (by simp [s, hh])

theorem weight_live_normalized : (∑ z : Live G, weight G z.val) = 1 := by
  rw [sum_live G (weight G) (fun z h => le_antisymm (le_of_not_gt h) (G.weight_nonneg z.1 z.2)),
    Fintype.sum_prod_type]
  exact G.weight_normalized

structure Rounded (b : ℕ) where
  numerator : Live G → ℕ
  numerator_sum : (∑ z, numerator z) = 2 ^ b
  numerator_pos : ∀ z, 0 < numerator z
  variation :
    finiteTotalVariation (fun z : Live G => weight G z.val)
      (fun z => (numerator z : ℝ) / ((2 ^ b : ℕ) : ℝ)) ≤
      (Fintype.card (Live G) : ℝ) / ((2 ^ b : ℕ) : ℝ)

variable {G} {b : ℕ}

theorem exists_rounding (hPrec : ∀ z : Live G, 1 ≤ weight G z.val * ((2 ^ b : ℕ) : ℝ)) :
    Nonempty (Rounded G b) := by
  classical
  obtain ⟨_, n, _, hRound, hSum, _, hTV⟩ :=
    exists_rounded (fun z : Live G => weight G z.val) (fun z => z.property.le)
      (weight_live_normalized G) b
  refine ⟨⟨n, hSum, ?_, hTV⟩⟩
  intro z
  have hFloor : 1 ≤ distributionFloorNumerator (2 ^ b) (fun z : Live G => weight G z.val) z := by
    unfold distributionFloorNumerator
    exact Nat.le_floor (by exact_mod_cast hPrec z)
  rw [hRound]
  omega

namespace Rounded

variable (R : Rounded G b)

def probability (z : Live G) : ℝ := (R.numerator z : ℝ) / ((2 ^ b : ℕ) : ℝ)

theorem probability_pos (z : Live G) : 0 < R.probability z := by
  unfold probability
  exact div_pos (by exact_mod_cast R.numerator_pos z) (by positivity)

theorem probability_normalized : (∑ z, R.probability z) = 1 := by
  have hd : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [probability, ← sum_div, ← Nat.cast_sum, R.numerator_sum, div_self hd]

def fullWeight (z : X × Y) : ℝ :=
  if h : 0 < weight G z then R.probability ⟨z,h⟩ else 0

theorem fullWeight_live (z : Live G) : R.fullWeight z.val = R.probability z :=
  dite_eq_left z.property

theorem fullWeight_zero (z : X × Y) (h : ¬0 < weight G z) : R.fullWeight z = 0 :=
  dite_eq_right h

theorem fullWeight_sum (f : X × Y → ℝ) :
    (∑ x, ∑ y, R.fullWeight (x,y) * f (x,y)) =
      ∑ z : Live G, R.probability z * f z.val := by
  have h : ∀ z, ¬0 < weight G z → R.fullWeight z * f z = 0 :=
    fun z hz => by rw [R.fullWeight_zero z hz, zero_mul]
  calc
    _ = ∑ z : X × Y, R.fullWeight z * f z :=
      (Fintype.sum_prod_type (fun z => R.fullWeight z * f z)).symm
    _ = ∑ z : Live G, R.fullWeight z.val * f z.val :=
      (sum_live G (fun z => R.fullWeight z * f z) h).symm
    _ = _ := by simp only [fullWeight_live]

def game : Game X Y A B where
  questionWeight x y := R.fullWeight (x,y)
  weight_nonneg x y := by
    unfold fullWeight
    split
    · exact (R.probability_pos _).le
    · exact le_rfl
  weight_normalized := by
    have h := R.fullWeight_sum fun _ => 1
    simp only [mul_one] at h
    exact h.trans R.probability_normalized
  predicate := G.predicate

@[simp]
theorem game_support_iff (x : X) (y : Y) :
    0 < R.game.questionWeight x y ↔ 0 < G.questionWeight x y := by
  change 0 < R.fullWeight (x,y) ↔ 0 < weight G (x,y)
  by_cases h : 0 < weight G (x,y)
  · rw [R.fullWeight_live ⟨(x,y),h⟩]
    exact iff_of_true (R.probability_pos _) h
  · rw [R.fullWeight_zero _ h]
    exact iff_of_false (lt_irrefl _) h

@[simp] theorem game_predicate : R.game.predicate = G.predicate := rfl

theorem exists_fair_sampler :
    ∃ sample : (Fin b → Bool) → Live G, ∀ f : X × Y → ℝ,
      (𝔼 t : Fin b → Bool, f (sample t).val) =
        ∑ x, ∑ y, R.game.questionWeight x y * f (x,y) := by
  obtain ⟨sample, hSample⟩ := exists_fair_bits_law R.numerator R.numerator_sum
  exact ⟨sample, fun f => (hSample fun z => f z.val).trans (R.fullWeight_sum f).symm⟩

end Rounded

/-- A single integer lower bound on the original positive masses suffices to
keep their support exactly. The selected bit budget also meets the TV bound. -/
theorem exists_rounding_with_gap_precision {c : ℝ} (L : ℕ)
    (hMass : ∀ z : Live G, 1 ≤ weight G z.val * L) :
    ∃ b, Nonempty (Rounded G b) ∧
      2 * (Fintype.card (Live G) : ℝ) / c < ((2 ^ b : ℕ) : ℝ) ∧
      b = Nat.clog 2 (L + ⌈2 * (Fintype.card (Live G) : ℝ) / c⌉₊ + 1) := by
  let C := 2 * (Fintype.card (Live G) : ℝ) / c
  let n := L + ⌈C⌉₊ + 1
  let b := Nat.clog 2 n
  have hN : n ≤ 2 ^ b := Nat.le_pow_clog (by decide) _
  have hL : ((L : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast
    (show L ≤ 2 ^ b by omega)
  have hPrec (z : Live G) : 1 ≤ weight G z.val * ((2 ^ b : ℕ) : ℝ) :=
    (hMass z).trans (mul_le_mul_of_nonneg_left hL z.property.le)
  obtain ⟨R⟩ := exists_rounding hPrec
  refine ⟨b, ⟨R⟩, ?_, rfl⟩
  have hBig : ((⌈C⌉₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast
    (show ⌈C⌉₊ + 1 ≤ 2 ^ b by omega)
  change C < ((2 ^ b : ℕ) : ℝ)
  linarith only [Nat.le_ceil C, hBig]

end Papers.LowTotalDegree.ProjectionPCPDyadicGame
