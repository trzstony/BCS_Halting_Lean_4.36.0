module

public import Papers.LowTotalDegree.BCSHalting.CVYFullTerminalSupport
public import Papers.LowTotalDegree.BCSHalting.CVYFullWordWalkExpectation
public import Papers.LowTotalDegree.BCSHalting.CVYFullWalkToSpectral
public import Papers.LowTotalDegree.BCSHalting.CVYFullHermitianDefects
import Mathlib.Tactic

/-! The actual full-support terminal law has at least the manuscript's
exact square/walk mixed defect. The only inequality is replacing empty
words by nonnegative-defect squares. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullTerminalDefect

open Matrix Finset Cslib CVYFullWordWalk CVYFullTerminalSupport CVYFullWordWalkExpectation
open CVYFullMatrixWalkEnergy CVYFullWalkEffects CVYFullWalkToSpectral CVYFullLabelEnergy
open CVYFullSpectralAmbientSlice CVYFullHermitianDefects
open scoped Matrix.Norms.Frobenius BigOperators ComplexOrder

variable {n S R I K : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype S] [DecidableEq S]
variable [Fintype I] [Fintype K] [Nonempty I] [Nonempty K]
local notation "M" => Matrix n n ℂ
local notation "MatEval" => (eval (A := unitary M))
local notation "m" => (Fintype.card S : ℝ)

def squareLoss (U : S → unitary M) : ℝ :=
  (∑ s, tau (1 - hermPart (U s) * hermPart (U s))) / m

omit [DecidableEq S] in
theorem square_loss_nonneg (U : S → unitary M) : 0 ≤ squareLoss U := by
  have h (s : S) : 0 ≤ tau (1 - hermPart (U s) * hermPart (U s)) :=
    div_nonneg (Complex.nonneg_iff.mp (hermPart_square_le (U s)).trace_nonneg).1 (by positivity)
  exact div_nonneg (Finset.sum_nonneg fun s _ => h s) (by positivity)

omit [DecidableEq S] [Nonempty n] in
theorem square_mean (U : S → unitary M) :
    (𝔼 s, normSq ((MatEval U (square s) : M) - 1)) = 4 * squareLoss U := by
  have h (s : S) : normSq ((MatEval U (square s) : M) - 1) =
      4 * tau (1 - hermPart (U s) * hermPart (U s)) := by
    change normSq (((U s * (U s * 1) : unitary M) : M) - 1) = _
    simp only [mul_one, Submonoid.coe_mul, normSq, square_defect_trace, tau, mul_div_assoc]
  simp only [h, squareLoss, ← mul_expect, Fintype.expect_eq_sum_div_card]

omit [Fintype S] [DecidableEq S] in
theorem pairTag_mean (U : S → unitary M) (G : RotationMap I K) (label : I → S ⊕ R)
    (rel : R → Word S) (j : ℕ) :
    (𝔼 a : PairTag I K j, normSq ((MatEval U
      (samplePair G label rel j a.1 a.2.1 a.2.2) : M) - 1)) =
      2 * defect G (fun i => labelOperator U (fun r => MatEval U (rel r)) (label i)) j := by
  let f (i : I) (a b : History K j) := normSq ((MatEval U (samplePair G label rel j i a b) : M) - 1)
  let X := iterate G (fun i => labelOperator U (fun r => MatEval U (rel r)) (label i)) j
  have hInner (i : I) : (𝔼 a : History K j × History K j, f i a.1 a.2) =
      𝔼 a : History K j, 𝔼 b : History K j, f i a b := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
  have hFlat : (𝔼 a : PairTag I K j, f a.1 a.2.1 a.2.2) =
      𝔼 i : I, 𝔼 a : History K j, 𝔼 b : History K j, f i a b := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    exact Finset.expect_congr rfl fun i _ => hInner i
  have hConcrete : (𝔼 i : I, 𝔼 a : History K j, 𝔼 b : History K j, f i a b) =
      𝔼 i : I, 2 * (1 - normSq (X i)) :=
    Finset.expect_congr rfl fun i _ => sample_pair_moment U G label rel j i
  refine hFlat.trans (hConcrete.trans ?_)
  simp only [expect_sub_distrib, Fintype.expect_const, ← mul_expect, normSq,
    ← expect_div, defect, hmass, mass, X]

set_option maxHeartbeats 800000 in
-- Rewrite the merged support law by its exact finite atom pushforward.
theorem terminal_defect_ge (U : S → unitary M) (G : RotationMap I K) (label : I → S ⊕ R)
    (rel : R → Word S) (s₀ : S) (j : ℕ) (p : ℝ) (hp' : p ≤ 1) :
    p * (4 * squareLoss U) + (1 - p) *
      (2 * defect G (fun i => labelOperator U (fun r => MatEval U (rel r)) (label i)) j) ≤
        ∑ w ∈ terminalSupport G label rel s₀ j,
          wordMass G label rel s₀ p j w * normSq ((MatEval U w : M) - 1) := by
  let d (w : Word S) := normSq ((MatEval U w : M) - 1)
  let raw (a : PairTag I K j) := samplePair G label rel j a.1 a.2.1 a.2.2
  have hEach (a : PairTag I K j) : d (raw a) ≤ d (terminalWord G label rel s₀ j (.inr a)) := by
    change d (raw a) ≤ d (if raw a = [] then square s₀ else raw a)
    by_cases h : raw a = []
    · have hZero : d ([] : Word S) = 0 := by simp [d, normSq]
      rw [h, hZero, ite_eq_left (rfl : ([] : Word S) = [])]
      exact div_nonneg (sq_nonneg _) (by positivity)
    · rw [ite_eq_right h]
  have hsq := square_mean U
  have hPair := pairTag_mean U G label rel j
  change p * (4 * squareLoss U) + (1 - p) * _ ≤
    ∑ w ∈ terminalSupport G label rel s₀ j, wordMass G label rel s₀ p j w * d w
  rw [support_sum_push, Fintype.sum_sum_type, ← hsq, ← hPair]
  have hDom := Finset.expect_le_expect (s := (Finset.univ : Finset (PairTag I K j)))
    fun a _ => hEach a
  have hDom' := mul_le_mul_of_nonneg_left hDom (sub_nonneg.mpr hp')
  refine add_le_add ?_ ?_
  · simp only [tagMass, terminalWord, Sum.elim_inl, Fintype.expect_eq_sum_div_card]
    change p * ((∑ s, d (square s)) / m) ≤ ∑ s, (p / m) * d (square s)
    rw [show p * ((∑ s, d (square s)) / m) = (p / m) * ∑ s, d (square s) by ring, Finset.mul_sum]
  · refine hDom'.trans_eq ?_
    simp only [tagMass, Sum.elim_inr, Fintype.expect_eq_sum_div_card]
    let t := fun a : PairTag I K j => d (terminalWord G label rel s₀ j (.inr a))
    let k : ℝ := Fintype.card (PairTag I K j)
    change (1 - p) * ((∑ a, t a) / k) = ∑ a, ((1 - p) / k) * t a
    rw [show (1 - p) * ((∑ a, t a) / k) = ((1 - p) / k) * ∑ a, t a by ring, Finset.mul_sum]

end Papers.LowTotalDegree.BCSHalting.CVYFullTerminalDefect
