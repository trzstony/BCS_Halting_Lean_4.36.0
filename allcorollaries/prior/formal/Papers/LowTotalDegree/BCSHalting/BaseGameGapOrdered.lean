module

public import Papers.LowTotalDegree.BCSHalting.BaseStrategyApproximationOrdered
import Mathlib.Tactic

/-! Translate the quantitative approximate-tuple obstruction into the
actual base-game soundness gap, over unrestricted mixed strategies. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseGameGapOrdered

open Finset Matrix QuantumParallelRepetition BaseGame BaseStrategyApproximationOrdered
open BaseGapArithmetic BaseWeightedRelators BaseSchmidtPreparation BaseRestrictionGap
open HaltingConjugacyWords SlofstraSixRows BaseRowOrder

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] [Nonempty X]
variable (D : Layout X V)

def supportedPairs : Finset (X × V) :=
  Finset.univ.filter (fun p => p.2 ∈ D.support p.1)

theorem supported_nonempty : (supportedPairs D).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨j,hj⟩ := D.nonempty x
  exact ⟨(x,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

/-- The exact minimum incidence probability is chosen from a finite
rational list, retaining the actual nonuniformity across row widths. -/
def incidenceMin : ℚ :=
  ((supportedPairs D).image fun p => mass D p.1 p.2).min'
    ((supported_nonempty D).image _)

theorem incidenceMin_pos : 0 < incidenceMin D := by
  let m := (supportedPairs D).image fun p => mass D p.1 p.2
  have hm : incidenceMin D ∈ m := Finset.min'_mem _ _
  obtain ⟨⟨x,j⟩, h, he⟩ := Finset.mem_image.mp hm
  have hj : j ∈ D.support x := (Finset.mem_filter.mp h).2
  rw [← he, mass, ite_eq_left hj]
  have hc : (0 : ℚ) < (D.support x).card := by exact_mod_cast Finset.card_pos.mpr (D.nonempty x)
  have hx : (0 : ℚ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  positivity

theorem incidenceMin_le (x : X) (j : V) (hj : j ∈ D.support x) :
    (incidenceMin D : ℝ) ≤ (game D).questionWeight x j := by
  change (incidenceMin D : ℝ) ≤ (mass D x j : ℝ)
  exact_mod_cast Finset.min'_le _ (mass D x j)
    (Finset.mem_image_of_mem (fun p => mass D p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (x,j), hj⟩ : (x,j) ∈ supportedPairs D))

def countA : ℕ := 3 * Fintype.card V + Fintype.card (Check D) * (maxLen D) ^ 2

def baseGap (ξ : ℚ) : ℚ := rationalGap (incidenceMin D) ξ (countA D) (maxLen D)

private theorem countA_ge_one : (1 : ℚ) ≤ countA D := by
  let _ : Nonempty V := ⟨(D.nonempty (Classical.choice ‹Nonempty X›)).choose⟩
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  have h : 1 ≤ countA D := by unfold countA; omega
  exact_mod_cast h

theorem baseGap_pos {ξ : ℚ} (hξ : 0 < ξ) : 0 < baseGap D ξ :=
  rationalGap_pos (incidenceMin_pos D) hξ (zero_lt_one.trans_le (countA_ge_one D))
    (Nat.cast_nonneg _)

theorem baseGap_le_one {ξ : ℚ} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 4) :
    (baseGap D ξ : ℝ) ≤ 1 := by
  rw [baseGap, rationalGap_cast]
  have hm : (incidenceMin D : ℝ) ≤ 1 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨j,hj⟩ := D.nonempty x
    apply (incidenceMin_le D x j hj).trans
    have h₁ := Finset.single_le_sum
      (f := (game D).questionWeight x) (fun y _ => (game D).weight_nonneg x y) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum
      (f := (game D).marginalX) (fun y _ => (game D).marginalX_nonneg y) (Finset.mem_univ x)
    exact h₁.trans (h₂.trans_eq (game D).marginalX_normalized)
  have hc : 1 ≤ (countA D : ℝ) := by exact_mod_cast countA_ge_one D
  have hL : 1 ≤ ((maxLen D : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) (maxLen D)]
  have hξ₀ : (0 : ℝ) ≤ ξ := by exact_mod_cast hξ
  have hξ₁ : (ξ : ℝ) ≤ 1 := by exact_mod_cast hξ'.trans (by norm_num : (1 / 4 : ℚ) ≤ 1)
  have hpow : (ξ : ℝ) ^ 4 ≤ 1 := by
    have hh := pow_le_pow_left₀ hξ₀ hξ₁ 4
    simpa using hh
  have hc₂ : 1 ≤ (countA D : ℝ) ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hc 2
  have hL₄ : 1 ≤ ((maxLen D : ℝ) + 1) ^ 4 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL 4
  have hden : (1 : ℝ) ≤ 64 * (countA D : ℝ) ^ 2 * ((maxLen D : ℝ) + 1) ^ 4 := by
    have hh := mul_le_mul hc₂ hL₄ (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    linarith only [hh]
  apply (div_le_one (zero_lt_one.trans_le hden)).2
  have ht := mul_le_mul hm hpow (pow_nonneg hξ₀ _) (by norm_num)
  rw [mul_one] at ht
  exact ht.trans hden

/-- Once the solution-quotient restriction supplies a dimension-free
obstruction at tolerance ξ, the actual compiled base game's stated
rational gap follows for arbitrary mixed-state POVM strategies. -/
theorem value_le_one_sub_gap (O : Order D) {ξ : ℚ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 4)
    (noTuple : ∀ (m : ℕ) (F : Finset (Fin m)), F.Nonempty → ∀ Z : V → U F,
      (∀ j, Z j * Z j = 1) →
      (∀ r : Check D, hsDistance (eval Z (word D O r) * signedUnitary F (sign D r)) 1
        ≤ (ξ : ℝ)) → False) :
    entangledValue (game D) ≤ 1 - (baseGap D ξ : ℝ) := by
  apply entangledValue_gap_of_obstruction (game D) _ (baseGap_le_one D hξ.le hξ')
  intro S hS
  obtain ⟨T, hT, hLegal, hWin⟩ := BaseStrategyRows.exists_legal_projective D S
  obtain ⟨m, lam, hn, P, Q, hLam, hP, hLeg, hOut⟩ := strategy_diagonal_form T hT
    (legal D) (BaseStrategyRows.defaultAnswer D) (fun _ => false)
    (BaseStrategyRows.defaultAnswer_legal D) hLegal
  have hScore : (pureS D lam P Q hn).winProbability = T.winProbability := by
    unfold Strategy.winProbability
    simp_rw [show ∀ x j a b, (pureS D lam P Q hn).outcomeProbability x j a b =
      T.outcomeProbability x j a b from hOut]
  have hξr : 0 < (ξ : ℝ) := by exact_mod_cast hξ
  have hξr' : (ξ : ℝ) ≤ 1 / 4 := by
    have h : (ξ : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hξ'
    norm_num at h ⊢
    exact h
  have hp : 0 < (incidenceMin D : ℝ) := by exact_mod_cast incidenceMin_pos D
  have hLoss : 1 - (pureS D lam P Q hn).winProbability ≤ (baseGap D ξ : ℝ) := by
    rw [hScore]
    linarith only [hS, hWin]
  have hLoss' := hLoss
  rw [baseGap, rationalGap_cast] at hLoss'
  have hCount : ((countA D : ℚ) : ℝ) =
      3 * (Fintype.card V : ℝ) + Fintype.card (Check D) * (maxLen D : ℝ) ^ 2 := by
    rw [Rat.cast_natCast]
    simp only [countA, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [hCount, Rat.cast_natCast] at hLoss'
  obtain ⟨F, Z, hF, hZ, hApprox⟩ := approx_of_diagonal D lam P Q hn O hP hLeg hLam hp
    hξr.le hξr' (incidenceMin_le D) hLoss'
  exact noTuple m F hF Z hZ (fun r => (hApprox r).trans (by linarith only [hξr]))

end Papers.LowTotalDegree.BCSHalting.BaseGameGapOrdered
