module

public import Papers.LowTotalDegree.BCSHalting.CVYBitDecodeChain
public import Papers.LowTotalDegree.BCSHalting.CVYBitWordReadout
import Mathlib.Tactic

/-! The first, hidden-parameter identification step of the CVY bit proof.
Uniform z replaces the hidden-point edge by the actual inner line decoder
prediction bound. The input state is never changed. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum StrategyMatrix
open MixedBlock (prob)
open RecoveryDistance (prob_map prob_mono)
open scoped BigOperators ComplexOrder

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "W" => Point F s → F

noncomputable def cvyProbeRestrict (t : F) (z : Point F s) (w : W) : Polynomial F :=
  restrictLine (cvyWordPolynomial s w) (momentPoint s t) z

theorem cvyProbeRestrict_degree (t : F) (z : Point F s) (w : W) :
    (cvyProbeRestrict t z w).natDegree ≤ s :=
  (natDegree_restrictLine_le _ _ _).trans (cvyWordPolynomial_degree _ _)

theorem cvyProbeRestrict_eval (t u : F) (z : Point F s) {w : W} (hw : w ∈ EndToEnd.code F s s) :
    (cvyProbeRestrict t z w).eval u = w (probePoint t z u) :=
  (eval_restrictLine _ _ _ _).trans (cvyWordPolynomial_eval hw _)

theorem cvyHidden_expect_uniform (t : F) (f : Point F s → ℝ) :
    (𝔼 z : Point F s, 𝔼 u : NonzeroParameter F, f (probePoint t z u.val)) =
      𝔼 y : Point F s, f y := by
  rw [Finset.expect_comm]
  calc
    _ = (𝔼 _u : NonzeroParameter F, 𝔼 y : Point F s, f y) := by
      apply expect_congr rfl
      intro u _
      exact Fintype.expect_equiv
        ((Equiv.smulRight u.property).trans (Equiv.addLeft (momentPoint s t))) _ _ fun _ => rfl
    _ = _ := Fintype.expect_const _

/-- At fixed j,t, Alice's full H agrees with Bob's measured inner polynomial
on the probe line, up to six times the hidden comparison, prediction, and
global consistency errors. This statement averages only over z, exactly as
required before using the direct test with the same Alice question. -/
theorem cvyHiddenProbe_whole {ρ : Density} (hρ : ρ.PosSemidef) (hq : 2 * s + 1 ≤ Fintype.card F)
    (t : F) (H : Point F s → POVM (Coefficients F s) ι) (B : Point F s → POVM F κ)
    (P : POVM W ι) (Q : POVM W κ) (hQ : ∀ w ∉ EndToEnd.code F s s, Q.effect w = 0) :
    (𝔼 z : Point F s, prob ρ (H z) Q (fun a w => polynomialOfCoefficients s a ≠
      cvyProbeRestrict t z w)) ≤ 6 * (
      (𝔼 z : Point F s, 𝔼 u : NonzeroParameter F,
        prob ρ (H z) (B (probePoint t z u.val)) (fun a b => coefficientEval s u.val a ≠ b)) +
      (𝔼 y : Point F s, prob ρ P (B y) (fun w b => w y ≠ b)) +
      prob ρ P Q (· ≠ ·)) := by
  let X (z : Point F s) (u : NonzeroParameter F) :=
    prob ρ (H z) (B (probePoint t z u.val)) (fun a b => coefficientEval s u.val a ≠ b)
  let Y (y : Point F s) := prob ρ P (B y) (fun w b => w y ≠ b)
  let G := prob ρ P Q (· ≠ ·)
  have hstep (z : Point F s) :
      prob ρ (H z) Q (fun a w => polynomialOfCoefficients s a ≠ cvyProbeRestrict t z w) ≤
        6 * ((𝔼 u : NonzeroParameter F, X z u) +
          (𝔼 u : NonzeroParameter F, Y (probePoint t z u.val)) + G) := by
    let E (u : NonzeroParameter F) := mapOutcome (fun w => w (probePoint t z u.val)) P
    have h := cvyPuncturedChain hρ hq (H z) Q (polynomialOfCoefficients s)
      (cvyProbeRestrict t z) polynomialOfCoefficients_degree (cvyProbeRestrict_degree t z)
      (fun u => B (probePoint t z u.val)) E
    have hp (u : NonzeroParameter F) : prob ρ (E u) (B (probePoint t z u.val)) (· ≠ ·) =
        Y (probePoint t z u.val) := by
      have he := prob_map hρ P (B (probePoint t z u.val))
        (fun w => w (probePoint t z u.val)) id (· ≠ ·)
      rwa [mapOutcome_id] at he
    have hq' (u : NonzeroParameter F) :
        prob ρ (E u) Q (fun z' b => z' ≠ (cvyProbeRestrict t z b).eval u.val) ≤ G := by
      have he := prob_map hρ P Q (fun w => w (probePoint t z u.val)) id
        (fun z' b => z' ≠ (cvyProbeRestrict t z b).eval u.val)
      rw [mapOutcome_id] at he
      change _ = _ at he
      rw [he]
      refine (cvy_prob_congr_supported ρ P Q _ (fun a b => a (probePoint t z u.val) ≠
        b (probePoint t z u.val)) ?_).le.trans ?_
      · intro a b _ hb
        have hmem : b ∈ EndToEnd.code F s s := by
          by_contra hn
          exact hb (hQ _ hn)
        rw [id_eq, cvyProbeRestrict_eval t u.val z hmem]
      · exact prob_mono hρ P Q (fun _ _ hne heq => hne (congrFun heq _))
    simp only [eval_polynomialOfCoefficients, hp] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 6))
    apply add_le_add le_rfl
    rw [← Fintype.expect_const (ι := NonzeroParameter F) G]
    exact expect_le_expect fun u _ => hq' u
  change _ ≤ 6 * ((𝔼 z : Point F s, 𝔼 u : NonzeroParameter F, X z u) +
    (𝔼 y : Point F s, Y y) + G)
  calc
    _ ≤ 𝔼 z : Point F s, 6 * ((𝔼 u : NonzeroParameter F, X z u) +
        (𝔼 u : NonzeroParameter F, Y (probePoint t z u.val)) + G) :=
      expect_le_expect fun z _ => hstep z
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
        cvyHidden_expect_uniform]

end Papers.LowTotalDegree.BCSHalting.CVY
