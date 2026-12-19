module

public import Papers.LowTotalDegree.BCSHalting.CVYBitWordReadout
import Mathlib.Tactic

/-! Unconditional Theorem 1 in the polynomial readout form used twice in
the CVY bit decoder, with exact uniform sampling and original spaces. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum StrategyMatrix
open MixedBlock (prob)
open scoped BigOperators ComplexOrder

variable {F ι κ U : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype U] {m d : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "W" => Point F m → F
local notation "Line" => LocalVerifierSampler.Line F m

theorem cvyWholeLineExpectation {ρ : Density} (hρ : ρ.PosSemidef)
    (hm : 0 < m) (hq : d < Fintype.card F) (A : Line → POVM U ι)
    (p : Line → U → Polynomial F) (hp : ∀ l u, (p l u).natDegree ≤ d)
    (Q : POVM W κ) (hQ : ∀ w ∉ EndToEnd.code F m d, Q.effect w = 0) :
    (∑ S, EndToEnd.lineLaw S * prob ρ (bitLinePOVM hm A p S) Q (fun g w => ∃ x ∈ S, g x ≠ w x)) =
      𝔼 l : Line, prob ρ (A l) Q (fun u w => p l u ≠
        restrictLine (cvyWordPolynomial d w) (LocalVerifierSampler.base l)
          (LocalVerifierSampler.direction l)) := by
  classical
  let f (S : Finset (Point F m)) :=
    EndToEnd.lineLaw S * prob ρ (bitLinePOVM hm A p S) Q (fun g w => ∃ x ∈ S, g x ≠ w x)
  change (∑ S, f S) = _
  have hs : (∑ S, f S) = ∑ S ∈ EndToEnd.lines, f S := by
    symm
    refine sum_subset (subset_univ _) fun S _ hS => ?_
    simp only [f, EndToEnd.lineLaw, ite_eq_right hS, zero_mul]
  rw [hs, sum_subtype EndToEnd.lines (fun _ => Iff.rfl) f,
    Fintype.expect_eq_sum_div_card, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro l _
  have hw : EndToEnd.lineLaw l.val = (Fintype.card Line : ℝ)⁻¹ := by
    rw [EndToEnd.lineLaw, ite_eq_left l.property, one_div, Fintype.card_coe]
  simp only [f]
  rw [hw, mul_comm, bitLinePOVM_on, cvyLineWord_prob_eq hρ hq l (A l) Q (p l) (hp l) hQ]

theorem cvyPointExpectation_eq {ρ : Density} (P : POVM W ι) (B : Point F m → POVM F κ)
    (hP : ∀ w ∉ EndToEnd.code F m d, P.effect w = 0) :
    (∑ x, prob ρ P (B x) (fun w a => w x ≠ a) / Fintype.card (Point F m)) =
      𝔼 x : Point F m,
        prob ρ P (B x) (fun w a => MvPolynomial.eval x (cvyWordPolynomial d w) ≠ a) :=
  calc
    _ = 𝔼 x : Point F m, prob ρ P (B x) (fun w a => w x ≠ a) := by
      rw [Fintype.expect_eq_sum_div_card, sum_div]
    _ = _ := by
      apply expect_congr rfl
      intro x _
      apply cvy_prob_congr_supported
      intro w a hw _
      have hw' : w ∈ EndToEnd.code F m d := by
        by_contra hn
        exact hw (hP _ hn)
      rw [cvyWordPolynomial_eval hw']

/-- Complete polynomial-aware application of Theorem 1. Codeword outcomes
are kept finite; all readouts operate on the original state and spaces. -/
theorem cvyPolynomialDecoder {ρ : Density} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hm : 0 < m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (A : Line → POVM U ι) (p : Line → U → Polynomial F) (B : Point F m → POVM F κ)
    (hp : ∀ l u, (p l u).natDegree ≤ d) :
    ∃ (P : POVM W ι) (Q : POVM W κ),
      EndToEnd.IsProjPOVM P ∧ EndToEnd.IsProjPOVM Q ∧
      (∀ w ∉ EndToEnd.code F m d, P.effect w = 0) ∧
      (∀ w ∉ EndToEnd.code F m d, Q.effect w = 0) ∧
      (𝔼 x : Point F m, prob ρ P (B x) (fun w a => MvPolynomial.eval x (cvyWordPolynomial d w) ≠ a))
        ≤ RevisedTensor.revisedConstant 100 * bitParamLineLoss ρ A p B ∧
      prob ρ P Q (· ≠ ·) ≤ RevisedTensor.revisedConstant 100 * bitParamLineLoss ρ A p B ∧
      (𝔼 l : Line, prob ρ (A l) Q (fun u w => p l u ≠
        restrictLine (cvyWordPolynomial d w) (LocalVerifierSampler.base l)
          (LocalVerifierSampler.direction l))) ≤
        RevisedTensor.revisedConstant 100 * bitParamLineLoss ρ A p B := by
  obtain ⟨P, Q, hPa, hQa, hPs, hQs, hpoint, hglobal, hwhole⟩ :=
    cvyLineDecoder hρ htr hm hq A p B hp
  refine ⟨P, Q, hPa, hQa, hPs, hQs, ?_, hglobal, ?_⟩
  · rwa [← cvyPointExpectation_eq P B hPs]
  · rwa [← cvyWholeLineExpectation hρ hm (by omega) A p hp Q hQs]

end Papers.LowTotalDegree.BCSHalting.CVY
