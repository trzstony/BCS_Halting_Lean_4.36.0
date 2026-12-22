module

public import Papers.LowTotalDegree.BCSHalting.GameDilation
public import Papers.LowTotalDegree.BCSHalting.OutcomeLegalize
public import CslibFrontier.Foundations.Quantum.Algebra.CStar
import Mathlib.Tactic

/-! Legalizing an exact projective row, including on the unused dilated
complement, and extracting exact sign relations. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ProjectiveLegalRows

open QuantumParallelRepetition Finset
open Cslib.Quantum (Measurement)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A C d : Type} [Fintype A] [Fintype C] [Fintype d] [DecidableEq d]

def asMeasurement (P : POVM A d) : Measurement A (Matrix d d ℂ) where
  effect := P.effect
  nonneg a := (P.positive a).nonneg
  sum_effect := P.complete

/-- The existing outcome pushforward is projective when its source is
projective. It groups projectors on the full dilation space. -/
theorem pushed_idempotent (P : POVM A d) (h : ∀ a, P.effect a * P.effect a = P.effect a)
    (f : A → C) (c : C) :
    (OutcomeRelabel.pushPOVM P f).effect c * (OutcomeRelabel.pushPOVM P f).effect c =
      (OutcomeRelabel.pushPOVM P f).effect c := by
  classical
  exact Cslib.Quantum.Measurement.IsProjective.map (M := asMeasurement P) h f c

/-- If all outputs of the map are legal, the grouped measurement vanishes
on the other outcomes as an operator, including on the unused complement. -/
theorem pushed_illegal_zero (P : POVM A d) (f : A → C)
    (legal : C → Prop) (hf : ∀ a, legal (f a)) (c : C) (hc : ¬ legal c) :
    (OutcomeRelabel.pushPOVM P f).effect c = 0 := by
  classical
  change (∑ a ∈ Finset.univ.filter (fun a => f a = c), P.effect a) = 0
  apply sum_eq_zero
  intro a ha
  exact (hc ((Finset.mem_filter.mp ha).2 ▸ hf a)).elim

noncomputable def observe (P : POVM A d) (f : A → ℂ) : Matrix d d ℂ :=
  ∑ a, f a • P.effect a

theorem observe_mul (P : POVM A d) (h : ∀ a, P.effect a * P.effect a = P.effect a)
    (f g : A → ℂ) : observe P f * observe P g = observe P (fun a => f a * g a) :=
  Cslib.Quantum.Measurement.IsProjective.sum_smul_mul_sum_smul (M := asMeasurement P) h f g

theorem observe_hermitian (P : POVM A d) (f : A → ℂ) (hf : ∀ a, star (f a) = f a) :
    (observe P f).IsHermitian := by
  have h (a : A) : star (P.effect a) = P.effect a := (P.positive a).isHermitian.eq
  change star (observe P f) = _
  simp only [observe, star_sum, star_smul, hf, h]

theorem observe_square (P : POVM A d) (h : ∀ a, P.effect a * P.effect a = P.effect a)
    (f : A → ℂ) (hf : ∀ a, f a * f a = 1) : observe P f * observe P f = 1 := by
  rw [observe_mul P h]
  simpa only [observe, hf, one_smul] using P.complete

theorem observe_commute (P : POVM A d) (h : ∀ a, P.effect a * P.effect a = P.effect a)
    (f g : A → ℂ) : Commute (observe P f) (observe P g) := by
  change observe P f * observe P g = observe P g * observe P f
  simp only [observe_mul P h, mul_comm]

/-- A row's pointwise parity on the supported answers is the exact operator
parity. Each position uses the same projective measurement. -/
theorem observe_parity (P : POVM A d) (h : ∀ a, P.effect a * P.effect a = P.effect a)
    (f g j : A → ℂ) (σ : ℂ)
    (hσ : ∀ a, P.effect a ≠ 0 → f a * g a * j a = σ) :
    observe P f * observe P g * observe P j = σ • (1 : Matrix d d ℂ) := by
  rw [observe_mul P h, observe_mul P h, ← P.complete, smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : P.effect a = 0
  · simp only [ha, smul_zero]
  · change (f a * g a * j a) • P.effect a = _
    rw [hσ a ha]

omit [Fintype C] [Fintype d] [DecidableEq d] in
/-- Apply a pointwise legalizing map after dilation. The map must preserve
accepted supported outcomes; its output has exactly legal projectors even
beyond the support of the lifted state. -/
theorem exists_legal_projective_win_ge {X Y B : Type}
    [Fintype X] [Fintype Y] [Fintype B] {G : Game X Y A B}
    (S : Strategy G) (a₀ : A) (b₀ : B) (legal : X → A → Prop)
    (f : X → A → A) (hf : ∀ x a, legal x (f x a))
    (hacc : ∀ x y a b, 0 < G.questionWeight x y → G.predicate x y a b = true →
      G.predicate x y (f x a) b = true) :
    ∃ T : Strategy G, GameDilation.IsProjective T ∧
      (∀ x a, ¬ legal x a → (T.aliceMeasurement x).effect a = 0) ∧
      S.winProbability ≤ T.winProbability := by
  obtain ⟨D, hD, hwin⟩ := GameDilation.exists_projective_win S a₀ b₀
  refine ⟨OutcomeRelabel.pushAlice (G' := G) D f, ⟨?_, hD.2⟩, ?_, ?_⟩
  · exact fun x a => pushed_idempotent (D.aliceMeasurement x) (hD.1 x) (f x) a
  · exact fun x a h => pushed_illegal_zero (D.aliceMeasurement x) (f x) (legal x) (hf x) a h
  · rw [← hwin]
    exact OutcomeLegalize.pushAlice_win_le D f rfl hacc

end Papers.LowTotalDegree.BCSHalting.ProjectiveLegalRows
