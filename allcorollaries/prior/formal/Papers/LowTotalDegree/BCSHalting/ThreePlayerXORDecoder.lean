module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORCoordinates
public import CslibFrontier.Foundations.Quantum.DensityMatrix
import Mathlib.Tactic

/-! The manuscript's completed square-POVM decoder. The two players'
measurements depend only on their own questions; the discarded third party
is traced out of the exact original mixed state. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORDecoder

open Matrix QuantumParallelRepetition ComparisonOperatorCauchy
open ThreePlayerXORFourier ThreePlayerXORCoordinates Cslib.Quantum
open Finset hiding expect
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y A B n m k : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype n] [Fintype m] [Fintype k]
  [DecidableEq A] [DecidableEq B] [DecidableEq n] [DecidableEq m] [DecidableEq k]

/-- The actual reduced density matrix on the first two parties. -/
def reduceRight {d k' : Type} [Fintype d] [Fintype k']
    (ρ : DensityMatrix (d × k')) : DensityMatrix d where
  matrix := partialTraceRight ρ.matrix
  positive := posSemidef_partialTraceRight ρ.positive
  trace_one := (trace_partialTraceRight _).trans ρ.trace_one

theorem reduceRight_expect {d k' : Type} [Fintype d] [Fintype k'] [DecidableEq k']
    (ρ : DensityMatrix (d × k')) (M : Matrix d d ℂ) :
    expect (reduceRight ρ) M = expect ρ (M ⊗ₖ (1 : Matrix k' k' ℂ)) := by
  classical
  unfold expect
  congr 1
  simp only [reduceRight, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, partialTraceRight_apply, Matrix.kronecker_apply, Matrix.one_apply,
    mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true, sum_mul]
  congr 1
  funext i
  exact sum_comm

/-- A stochastic classical postprocessing of a completed POVM. -/
noncomputable def stochasticPOVM {S C d : Type} [Fintype S] [Fintype C]
    [Fintype d] [DecidableEq d] (M : QuantumParallelRepetition.POVM S d) (R : S → C → ℝ)
    (hR : ∀ s a, 0 ≤ R s a) (hsum : ∀ s, ∑ a, R s a = 1) : QuantumParallelRepetition.POVM C d where
  effect a := ∑ s, R s a • M.effect s
  positive a := posSemidef_sum _ fun s _ => (M.positive s).smul (hR s a)
  complete := by
    rw [sum_comm]
    simp only [← sum_smul, hsum, one_smul, M.complete]

/-- Parseval completes the Fourier effects with positive missing mass at a
fixed fallback outcome. Each completed effect dominates its original square. -/
theorem exists_completed_squares {I d : Type} [Fintype I] [DecidableEq I]
    [Fintype d] [DecidableEq d] (U : (I → Bool) → Matrix d d ℂ)
    (hU : ∀ f, star (U f) * U f ≤ 1) :
    ∃ M : QuantumParallelRepetition.POVM (I → Bool) d,
      ∀ s, star (fourierCoeff U s) * fourierCoeff U s ≤ M.effect s := by
  obtain ⟨M, hM⟩ := exists_completed_fourierMeasurement U hU 0
  exact ⟨⟨M.effect, fun s => Matrix.nonneg_iff_posSemidef.mp (M.nonneg s), M.sum_effect⟩, hM⟩

private theorem expect_smul_real {d : Type} [Fintype d] (ρ : DensityMatrix d)
    (a : ℝ) (M : Matrix d d ℂ) : expect ρ (a • M) = a * expect ρ M := by
  simp only [expect, Matrix.mul_smul, Matrix.trace_smul]
  exact Complex.re_ofReal_mul _ _

private theorem expect_sum {d I : Type} [Fintype d] [Fintype I]
    (ρ : DensityMatrix d) (F : I → Matrix d d ℂ) :
    expect ρ (∑ i, F i) = ∑ i, expect ρ (F i) := by
  simp only [expect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

private theorem kronecker_sum_right {a b I : Type} [Fintype I]
    (P : Matrix a a ℂ) (Q : I → Matrix b b ℂ) :
    P ⊗ₖ (∑ i, Q i) = ∑ i, P ⊗ₖ Q i := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem kronecker_sum_left {a b I : Type} [Fintype I]
    (P : I → Matrix a a ℂ) (Q : Matrix b b ℂ) :
    (∑ i, P i) ⊗ₖ Q = ∑ i, P i ⊗ₖ Q := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem sum_swap_four {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (F : I → J → K → L → ℝ) :
    (∑ i, ∑ j, ∑ k', ∑ l, F i j k' l) = ∑ k', ∑ l, ∑ i, ∑ j, F i j k' l := by
  calc
    _ = ∑ i, ∑ k', ∑ j, ∑ l, F i j k' l := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k', ∑ i, ∑ j, ∑ l, F i j k' l := sum_comm
    _ = ∑ k', ∑ i, ∑ l, ∑ j, F i j k' l := sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- The actual decoded POVMs give the same acceptance as measuring the two
squares, drawing each coordinate locally, and testing the known projection. -/
theorem projectionChance_eq_povm (ρ : DensityMatrix (n × m)) (π : A → B) (a₀ : A) (b₀ : B)
    (M : QuantumParallelRepetition.POVM (A → Bool) n)
    (N : QuantumParallelRepetition.POVM (B → Bool) m) :
    (∑ a, ∑ b, if b = π a then expect ρ
      ((stochasticPOVM M (coordWeight a₀) (coordWeight_nonneg a₀) (coordWeight_sum a₀)).effect a
        ⊗ₖ
       (stochasticPOVM N (coordWeight b₀) (coordWeight_nonneg b₀) (coordWeight_sum b₀)).effect b)
       else 0) =
    ∑ s, ∑ t, projectionChance π a₀ b₀ s t * expect ρ (M.effect s ⊗ₖ N.effect t) := by
  have hPair (a : A) (b : B) :
      expect ρ
        ((∑ s, coordWeight a₀ s a • M.effect s) ⊗ₖ
         (∑ t, coordWeight b₀ t b • N.effect t)) =
      ∑ s, ∑ t, coordWeight a₀ s a * coordWeight b₀ t b *
        expect ρ (M.effect s ⊗ₖ N.effect t) := by
    simp only [kronecker_sum_left, kronecker_sum_right, Matrix.smul_kronecker,
      Matrix.kronecker_smul, expect_sum, expect_smul_real]
    simp only [mul_sum]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl (fun (s : A → Bool) _ => sum_congr rfl (fun (t : B → Bool) _ => ?_))
    ring
  change (∑ a, ∑ b, if b = π a then
    expect ρ ((∑ s, coordWeight a₀ s a • M.effect s) ⊗ₖ
      (∑ t, coordWeight b₀ t b • N.effect t)) else 0) = _
  simp only [hPair]
  trans ∑ a, ∑ b, ∑ s, ∑ t, if b = π a then
    coordWeight a₀ s a * coordWeight b₀ t b * expect ρ (M.effect s ⊗ₖ N.effect t) else 0
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hb : b = π a <;> simp [hb]
  rw [sum_swap_four]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [projectionChance, sum_mul, sum_ite_eq', mem_univ, ite_true]

/-- Exact squared mass scaled by the conditional coordinate-readout success
floor. It only uses the square effects on the original three-party state. -/
noncomputable def decodedMass (ρ : DensityMatrix ((n × m) × k)) (G : Game X Y A B)
    (π : X → Y → A → B) (U : X → (A → Bool) → Matrix n n ℂ)
    (V : Y → (B → Bool) → Matrix m m ℂ) : ℝ :=
  ∑ x, ∑ y, G.questionWeight x y * ∑ s, if Odd (level s) then
    squareMass ρ (fun e : X × Y => π e.1 e.2) (fun e => U e.1) (fun e => V e.2) (x, y) s /
      (level s : ℝ)
    else 0

open Classical in
/-- The decoding inequality in main.tex: E_edge ∑_{S odd} p_S / |S| is no
larger than the entangled value of the very same projection game. -/
theorem decodedMass_le_entangledValue
    (ρ : DensityMatrix ((n × m) × k)) (G : Game X Y A B) (π : X → Y → A → B)
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = π x y a)
    (a₀ : A) (b₀ : B)
    (U : X → (A → Bool) → Matrix n n ℂ) (V : Y → (B → Bool) → Matrix m m ℂ)
    (hU : ∀ x f, star (U x f) * U x f ≤ 1) (hV : ∀ y f, star (V y f) * V y f ≤ 1) :
    decodedMass ρ G π U V ≤ entangledValue G := by
  choose MA hMA using fun x => exists_completed_squares (U x) (hU x)
  choose MB hMB using fun y => exists_completed_squares (V y) (hV y)
  let ρ' := reduceRight ρ
  let strat : Strategy G :=
    { Alice := n, Bob := m, state := ρ',
      aliceMeasurement := fun x =>
        stochasticPOVM (MA x) (coordWeight a₀) (coordWeight_nonneg a₀) (coordWeight_sum a₀),
      bobMeasurement := fun y =>
        stochasticPOVM (MB y) (coordWeight b₀) (coordWeight_nonneg b₀) (coordWeight_sum b₀) }
  refine le_trans ?_ (le_csSup (winProbabilities_bddAbove G) ⟨strat, rfl⟩)
  unfold decodedMass Strategy.winProbability
  refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (G.weight_nonneg x y)
  simp only [hG, Strategy.outcomeProbability, Strategy.jointEffect, trace_eq_expect, strat,
    projectionChance_eq_povm]
  have hnonneg (s : A → Bool) (t : B → Bool) :
      0 ≤ expect ρ' ((MA x).effect s ⊗ₖ (MB y).effect t) :=
    trace_mul_posSemidef_nonneg ρ'.positive (((MA x).positive s).kronecker ((MB y).positive t))
  refine sum_le_sum fun s _ => ?_
  by_cases hs : Odd (level s)
  · simp only [ite_eq_left hs]
    let t := oddImage (π x y) s
    let D := star (fourierCoeff (U x) s) * fourierCoeff (U x) s
    let F := star (fourierCoeff (V y) t) * fourierCoeff (V y) t
    have hD : 0 ≤ D := star_mul_self_nonneg _
    have hF : 0 ≤ F := star_mul_self_nonneg _
    have hle : expect ρ' (D ⊗ₖ F) ≤ expect ρ' ((MA x).effect s ⊗ₖ (MB y).effect t) :=
      TraceCharacter.born_mono_effect ρ' hD hF (hMA x s) (hMB y t)
    have hmass : squareMass ρ (fun e : X × Y => π e.1 e.2)
        (fun e => U e.1) (fun e => V e.2) (x, y) s = expect ρ' (D ⊗ₖ F) := by
      exact (reduceRight_expect ρ (D ⊗ₖ F)).symm
    rw [hmass]
    calc
      _ ≤ (1 / (level s : ℝ)) * expect ρ' ((MA x).effect s ⊗ₖ (MB y).effect t) := by
        rw [one_div, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right hle (by positivity)
      _ ≤ projectionChance (π x y) a₀ b₀ s t * expect ρ' ((MA x).effect s ⊗ₖ (MB y).effect t) :=
        mul_le_mul_of_nonneg_right (one_div_level_le_projectionChance (π x y) a₀ b₀ s hs)
          (hnonneg s t)
      _ ≤ _ := single_le_sum (fun t' _ =>
        mul_nonneg (projectionChance_nonneg (π x y) a₀ b₀ s t') (hnonneg s t')) (mem_univ t)
  · simp only [ite_eq_right hs]
    exact sum_nonneg fun t _ =>
      mul_nonneg (projectionChance_nonneg (π x y) a₀ b₀ s t) (hnonneg s t)

#print axioms reduceRight_expect
#print axioms projectionChance_eq_povm
#print axioms decodedMass_le_entangledValue

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORDecoder
