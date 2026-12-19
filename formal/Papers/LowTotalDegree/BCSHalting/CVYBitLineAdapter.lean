module

public import Papers.LowTotalDegree.BCSHalting.CVYBitSamplerLaws
public import Papers.LowTotalDegree.BCSHalting.RecoveryLineAdapter
public import Papers.LowTotalDegree.RevisedTensor.Theorem11
import Mathlib.Tactic

/-! The exact CVY line-test interface to the verified unconditional line
decoder. A bounded univariate answer is conveyed to Theorem 1 as a word on
the geometric line. The uniform loss is unchanged by this adapter. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum StrategyMatrix
open BCSHalting.RecoveryDistance (prob_map)
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] {m d : ℕ}

/-- Interpret every submitted coefficient vector, including one with leading
zero entries, as a univariate polynomial of the answer degree. -/
noncomputable def polynomialOfCoefficients (d : ℕ) (c : Coefficients F d) : Polynomial F :=
  ∑ i : Fin (d + 1), Polynomial.monomial i.val (c i)

theorem polynomialOfCoefficients_degree (c : Coefficients F d) :
    (polynomialOfCoefficients d c).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)

theorem eval_polynomialOfCoefficients (c : Coefficients F d) (t : F) :
    (polynomialOfCoefficients d c).eval t = coefficientEval d t c := by
  simp only [polynomialOfCoefficients, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    coefficientEval_apply]

variable [Fintype F] [DecidableEq F]

noncomputable def lineAnswerWord (l : LocalVerifierSampler.Line F m) (p : Polynomial F) :
    Point F m → F := fun x =>
  if hx : x ∈ l.val then p.eval ((bitLineParameterEquiv l).symm ⟨x, hx⟩) else 0

theorem lineAnswerWord_at (l : LocalVerifierSampler.Line F m) (p : Polynomial F) (t : F) :
    lineAnswerWord l p (LocalVerifierSampler.point l t) = p.eval t := by
  rw [lineAnswerWord, dite_eq_left (LocalVerifierSampler.point_mem l t)]
  exact congrArg p.eval ((bitLineParameterEquiv l).symm_apply_apply t)

theorem lineAnswerWord_legal (l : LocalVerifierSampler.Line F m) (p : Polynomial F)
    (hp : p.natDegree ≤ d) : EndToEnd.Legal (EndToEnd.code F m d) l.val (lineAnswerWord l p) := by
  rw [← LocalVerifierSampler.line_eq l]
  exact (EndToEnd.legal_iff_univariate (LocalVerifierSampler.direction_ne_zero l) _).mpr
    ⟨p, hp, lineAnswerWord_at l p⟩

variable {ι κ U : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype U]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Group univariate labels into the legal word answers consumed by Theorem 1.
The off-support extension matters only for typing. -/
noncomputable def bitLinePOVM (hm : 0 < m)
    (A : LocalVerifierSampler.Line F m → POVM U ι)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F) :
    Finset (Point F m) → POVM (Point F m → F) ι := fun S =>
  if h : S ∈ EndToEnd.lines then mapOutcome (fun u => lineAnswerWord ⟨S, h⟩ (p ⟨S, h⟩ u)) (A ⟨S, h⟩)
  else mapOutcome (fun _ => 0) (A (Classical.choice (LocalVerifierSampler.line_nonempty hm)))

theorem bitLinePOVM_on (hm : 0 < m) (A : LocalVerifierSampler.Line F m → POVM U ι)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F) (l : LocalVerifierSampler.Line F m) :
    bitLinePOVM hm A p l.val = mapOutcome (fun u => lineAnswerWord l (p l u)) (A l) := by
  rw [bitLinePOVM, dite_eq_left l.property]

theorem bitLinePOVM_legal (hm : 0 < m) (A : LocalVerifierSampler.Line F m → POVM U ι)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F) (hp : ∀ l u, (p l u).natDegree ≤ d) :
    ∀ S, EndToEnd.lineLaw S ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) S g →
      (bitLinePOVM hm A p S).effect g = 0 := by
  intro S hS g hg
  have hmem : S ∈ EndToEnd.lines := by
    by_contra hn
    exact hS (ite_eq_right hn)
  rw [bitLinePOVM_on hm A p ⟨S, hmem⟩]
  apply mapOutcome_effect_zero
  intro u he
  exact hg (he ▸ lineAnswerWord_legal ⟨S, hmem⟩ (p ⟨S, hmem⟩ u) (hp _ _))

/-- Loss with the actual CVY uniform line and independent uniform parameter. -/
noncomputable def bitParamLineLoss (ρ : Density) (A : LocalVerifierSampler.Line F m → POVM U ι)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F) (B : Point F m → POVM F κ) : ℝ :=
  𝔼 l : LocalVerifierSampler.Line F m, 𝔼 t : F,
    MixedBlock.prob ρ (A l) (B (LocalVerifierSampler.point l t)) (fun u y => (p l u).eval t ≠ y)

theorem bitParamLineLoss_eq {ρ : Density} (hρ : ρ.PosSemidef) (hm : 0 < m)
    (A : LocalVerifierSampler.Line F m → POVM U ι)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F) (B : Point F m → POVM F κ) :
    MixedBlock.loss ρ EndToEnd.lineLaw (bitLinePOVM hm A p) B = bitParamLineLoss ρ A p B := by
  unfold MixedBlock.loss bitParamLineLoss
  rw [RecoveryLineAdapter.sum_line_points
    (fun S x => MixedBlock.prob ρ (bitLinePOVM hm A p S) (B x) (fun g a => g x ≠ a))]
  rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro l _
  have hw : EndToEnd.lineLaw l.val =
      (Fintype.card (LocalVerifierSampler.Line F m) : ℝ)⁻¹ := by
    rw [EndToEnd.lineLaw, ite_eq_left l.property, one_div, Fintype.card_coe]
  rw [hw, mul_comm]
  congr 1
  apply expect_congr rfl
  intro t _
  rw [bitLinePOVM_on, ← mapOutcome_id (B _), prob_map]
  · simp only [lineAnswerWord_at, id_eq, mapOutcome_id]
  · exact hρ

/-- Absolute theorem 1, with the exact CVY line-sampling convention. The
resulting projective measurements lie on the original spaces. -/
theorem cvyLineDecoder {ρ : Density} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hm : 0 < m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (A : LocalVerifierSampler.Line F m → POVM U ι)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F) (B : Point F m → POVM F κ)
    (hp : ∀ l u, (p l u).natDegree ≤ d) :
    MixedBlock.ThreeBounds ρ (EndToEnd.code F m d) EndToEnd.lineLaw (bitLinePOVM hm A p) B
      (RevisedTensor.revisedConstant 100) (bitParamLineLoss ρ A p B) := by
  rw [← bitParamLineLoss_eq hρ hm]
  exact RevisedTensor.theorem11_absolute hm hq hρ htr _ _ (bitLinePOVM_legal hm A p hp)

end Papers.LowTotalDegree.BCSHalting.CVY
