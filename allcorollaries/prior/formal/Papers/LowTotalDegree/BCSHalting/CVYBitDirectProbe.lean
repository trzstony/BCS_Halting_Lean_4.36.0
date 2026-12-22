module

public import Papers.LowTotalDegree.BCSHalting.CVYBitHiddenProbe
import Mathlib.Tactic

/-! Restore the direct CVY probe on the original state after identifying
Alice's entire hidden-parameter polynomial. The target may be a field
answer or the binary readout of the designated bit branch. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum StrategyMatrix
open MixedBlock (prob)
open RecoveryDistance (prob_mono)
open scoped BigOperators ComplexOrder

variable {F ι κ R : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype R] {s : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "W" => Point F s → F

theorem cvyProbeRestrict_zero (t : F) (z : Point F s) {w : W} (hw : w ∈ EndToEnd.code F s s) :
    (cvyProbeRestrict t z w).eval 0 = w (momentPoint s t) := by
  rw [cvyProbeRestrict_eval t 0 z hw, probePoint, zero_smul, add_zero]

/-- On the direct branch, Alice's decoded inner value at the curve point
agrees with the original Bob answer. Taking the identity compares field
values; taking the binary functional compares the bit. -/
theorem cvyDirectProbe_readout {ρ : Density} (hρ : ρ.PosSemidef)
    (hq : 2 * s + 1 ≤ Fintype.card F) (t : F)
    (H : Point F s → POVM (Coefficients F s) ι) (B : Point F s → POVM F κ)
    (P : POVM W ι) (Q : POVM W κ) (hQ : ∀ w ∉ EndToEnd.code F s s, Q.effect w = 0)
    (read : F → R) (N : POVM R κ) :
    prob ρ P N (fun w y => read (w (momentPoint s t)) ≠ y) ≤ 3 * (
      prob ρ P Q (· ≠ ·) +
      6 * ((𝔼 z : Point F s, 𝔼 u : NonzeroParameter F,
        prob ρ (H z) (B (probePoint t z u.val)) (fun a b => coefficientEval s u.val a ≠ b)) +
        (𝔼 y : Point F s, prob ρ P (B y) (fun w b => w y ≠ b)) + prob ρ P Q (· ≠ ·)) +
      (𝔼 z : Point F s, prob ρ (H z) N (fun a b => read (coefficientEval s 0 a) ≠ b))) := by
  let G := prob ρ P Q (· ≠ ·)
  let D (z : Point F s) := prob ρ (H z) N (fun a b => read (coefficientEval s 0 a) ≠ b)
  let L (z : Point F s) := prob ρ (H z) Q (fun a w => polynomialOfCoefficients s a ≠
    cvyProbeRestrict t z w)
  let T (w : W) := read (w (momentPoint s t))
  let U (a : Coefficients F s) := read (coefficientEval s 0 a)
  have hc (z : Point F s) : prob ρ P N (fun w y => T w ≠ y) ≤ 3 * (G + L z + D z) := by
    have h := cvyReadoutChain hρ P (H z) Q N T U T id
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3))
    have h1 : prob ρ P Q (fun a b => T a ≠ T b) ≤ G :=
      prob_mono hρ P Q (fun _ _ hn he => hn (congrArg T he))
    have h2 : prob ρ (H z) Q (fun a w => U a ≠ T w) ≤ L z := by
      refine (cvy_prob_congr_supported ρ (H z) Q _ (fun a w =>
        read ((polynomialOfCoefficients s a).eval 0) ≠ read ((cvyProbeRestrict t z w).eval 0))
        ?_).le.trans ?_
      · intro a w _ hw
        have hw' : w ∈ EndToEnd.code F s s := by
          by_contra hn
          exact hw (hQ _ hn)
        rw [eval_polynomialOfCoefficients, cvyProbeRestrict_zero t z hw']
      · exact prob_mono hρ (H z) Q (fun _ _ hn he => hn (congrArg (fun p => read (p.eval 0)) he))
    change _ + _ + D z ≤ G + L z + D z
    linarith
  calc
    _ = 𝔼 _z : Point F s, prob ρ P N (fun w y => T w ≠ y) :=
      (Fintype.expect_const _).symm
    _ ≤ 𝔼 z : Point F s, 3 * (G + L z + D z) := expect_le_expect fun z _ => hc z
    _ = 3 * (G + (𝔼 z : Point F s, L z) + (𝔼 z : Point F s, D z)) := by
      rw [← mul_expect, expect_add_distrib, expect_add_distrib, Fintype.expect_const]
    _ ≤ _ := by
      have he := cvyHiddenProbe_whole hρ hq t H B P Q hQ
      change (𝔼 z : Point F s, L z) ≤ _ at he
      change 3 * (G + (𝔼 z : Point F s, L z) + (𝔼 z : Point F s, D z)) ≤
        3 * (G + _ + (𝔼 z : Point F s, D z))
      linarith

end Papers.LowTotalDegree.BCSHalting.CVY
