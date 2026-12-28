module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSTraceVector
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracial
public import Papers.LowTotalDegree.Stability
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! The predictable-vector lemma of Halting-LCS §2 follows from the independently
verified tracial decoder. This is an alternative to the manuscript's minimax proof:
first average the actual line effects conditional on the point, then find a unit
vector in the range of one decoded projector by a normalized trace comparison. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialVector

open Matrix Finset Cslib.Quantum StrategyMatrix FilterIteration
open CVYBase (maxDensity maxDensity_psd maxDensity_pairTrace)
open CVYBase (normTrace normTrace_apply normTrace_one)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder Kronecker

open HaltingLCSTraceVector
section Conditional

variable {F D V : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype V] {m d : ℕ}

local notation "X" => (Fin m → F)
local notation "W" => (X → F)
local notation "M" => Matrix D D ℂ
local notation "ρ" => (maxDensity D)
local notation "μ" => (EndToEnd.lineLaw (F := F) (m := m))
local notation "C" => (EndToEnd.code F m d)
local notation "nX" => (Fintype.card X : ℝ)

local notation "H" => EuclideanSpace ℂ D

/-- The same threshold works for every field, degree, point dimension and
original Hilbert-space dimension. -/
def threshold (β : ℝ) : ℝ :=
  β / (6 * sharpBlockConstant HaltingLCSRevisedTracial.exceptionalIncidences)

theorem threshold_pos {β : ℝ} (hβ : 0 < β) : 0 < threshold β := by
  unfold threshold sharpBlockConstant
  positivity

/-- Strong form: the unit vector has mean prediction error below β for one
actual degree-bounded polynomial, even without maximizing point by point. -/
theorem predictable_polynomial (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨ (max m (2*d+1) ≤ Fintype.card F ∧ (d+1)^2 ≤ 2*Fintype.card F))
    (A : Finset X → POVM W D)
    (hLegal : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g → (A S).effect g = 0)
    {β : ℝ} (he : pointDefect hm A < threshold β) :
    ∃ f ∈ C, ∃ u : H, ‖u‖ = 1 ∧
      1 - ∑ x, qform ((conditionalPoint hm A x).effect (f x)) u / nX < β := by
  classical
  have hlegal' : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g →
      (transposePOVM (A S)).effect g = 0 := by
    intro S hS g hg
    change ((A S).effect g)ᵀ = 0
    rw [hLegal S hS g hg, transpose_zero]
  have hdecode := HaltingLCSRevisedTracial.either hm hq
    (fun S => transposePOVM (A S)) (conditionalPoint hm A) hlegal'
  rw [conditional_loss_eq] at hdecode
  obtain ⟨Q, hQ, hQc, _, _, _, _, hpoint, _⟩ := hdecode
  have hpoint' := incidence_loss_eq hm A (fun _ => Q) (fun x w => w x)
  change HaltingLCSTracialLine.linePointError (fun S => transposePOVM (A S)) Q = _ at hpoint'
  rw [hpoint', ← score_average] at hpoint
  let K := 6 * sharpBlockConstant HaltingLCSRevisedTracial.exceptionalIncidences
  have hK : 0 < K := by unfold K sharpBlockConstant; positivity
  have he' : K * pointDefect hm A < β := by
    change pointDefect hm A < β / K at he
    simpa only [mul_comm] using (lt_div_iff₀ hK).mp he
  have hs : 1 - β < ∑ f, normTrace (scoreOp (conditionalPoint hm A) f * Q.effect f) := by
    have hh := hpoint.trans_lt he'
    linarith only [hh]
  obtain ⟨f, hf, u, hu, _, hscore⟩ := extract_in_projector (conditionalPoint hm A) Q hQ β hs
  have hf' : f ∈ C := by by_contra hn; exact hf (hQc f hn)
  exact ⟨f, hf', u, hu, by rwa [qform_scoreOp] at hscore⟩

/-- Halting-LCS lemma lem:trace-vector, with the exact pointwise maximum and
uniform point average. The proof does not depend on the lemma's own
manuscript proof: its input is the independently derived tracial decoder. -/
theorem predictable_vector (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨ (max m (2*d+1) ≤ Fintype.card F ∧ (d+1)^2 ≤ 2*Fintype.card F))
    (A : Finset X → POVM W D)
    (hLegal : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g → (A S).effect g = 0)
    {β : ℝ} (he : pointDefect hm A < threshold β) :
    ∃ u : H, ‖u‖ = 1 ∧ 1 - ∑ x, maxProb (conditionalPoint hm A x) u / nX < β := by
  classical
  obtain ⟨f, _, u, hu, h⟩ := predictable_polynomial hm hq A hLegal he
  refine ⟨u, hu, lt_of_le_of_lt ?_ h⟩
  apply sub_le_sub_left
  exact sum_le_sum fun x _ => div_le_div_of_nonneg_right (le_maxProb _ _ (f x)) (by positivity)

/-- The same lemma with actual finite univariate reply labels and their
legal degree-bounded polynomial interpretation. -/
theorem predictable_vector_parameterized {U : Type} [Fintype U] (hm : 0 < m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨ (max m (2*d+1) ≤ Fintype.card F ∧ (d+1)^2 ≤ 2*Fintype.card F))
    (A : LocalVerifierSampler.Line F m → POVM U D)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F)
    (hp : ∀ l u, (p l u).natDegree ≤ d) {β : ℝ}
    (he : quadraticDefect hm (CVY.bitLinePOVM hm A p) 1 < threshold β) :
    ∃ u : H, ‖u‖ = 1 ∧
      1 - ∑ x, maxProb (conditionalPoint hm (CVY.bitLinePOVM hm A p) x) u / nX < β := by
  rw [quadraticDefect_one] at he
  exact predictable_vector hm hq (CVY.bitLinePOVM hm A p) (CVY.bitLinePOVM_legal hm A p hp) he

end Conditional

end Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialVector

#print axioms Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialVector.predictable_vector_parameterized
