module

public import Papers.LowTotalDegree.BCSHalting.ProjectiveDecoderSelection
public import Papers.LowTotalDegree.Comparison
public import Papers.LowTotalDegree.FilterIteration
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic

/-! Raw finite-dimensional Born events, including continuity in all three arguments. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset
open scoped ComplexOrder Kronecker

variable {N M A B : Type*} [Fintype N] [Fintype M] [Fintype A] [Fintype B]

open scoped Classical in
noncomputable def rawBorn (ρ : Matrix (N × M) (N × M) ℂ)
    (P : A → Matrix N N ℂ) (Q : B → Matrix M M ℂ) (bad : A → B → Prop) : ℝ :=
  ∑ a, ∑ b, if bad a b then ((P a ⊗ₖ Q b) * ρ).trace.re else 0

omit [Fintype A] [Fintype B] [Fintype N] [Fintype M] in
theorem continuous_seed_kron {T : Type*} [TopologicalSpace T]
    {P : T → Matrix N N ℂ} {Q : T → Matrix M M ℂ}
    (hP : Continuous P) (hQ : Continuous Q) :
    Continuous fun t => P t ⊗ₖ Q t := by
  apply continuous_matrix
  intro i j
  change Continuous (fun t => P t i.1 j.1 * Q t i.2 j.2)
  exact ((continuous_apply j.1).comp ((continuous_apply i.1).comp hP)).mul
    ((continuous_apply j.2).comp ((continuous_apply i.2).comp hQ))

theorem continuous_rawBorn {T : Type*} [TopologicalSpace T]
    {ρ : T → Matrix (N × M) (N × M) ℂ} {P : T → A → Matrix N N ℂ}
    {Q : T → B → Matrix M M ℂ} (hρ : Continuous ρ) (hP : Continuous P) (hQ : Continuous Q)
    (bad : A → B → Prop) : Continuous fun t => rawBorn (ρ t) (P t) (Q t) bad := by
  classical
  unfold rawBorn
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  by_cases h : bad a b
  · simp only [ite_eq_left h]
    exact Complex.continuous_re.comp
      (((continuous_seed_kron ((continuous_apply a).comp hP)
        ((continuous_apply b).comp hQ)).matrix_mul hρ).matrix_trace)
  · simp only [ite_eq_right h]
    exact continuous_const

theorem measurable_rawBorn {T : Type*} [MeasurableSpace T]
    {ρ : T → Matrix (N × M) (N × M) ℂ} {P : T → A → Matrix N N ℂ}
    {Q : T → B → Matrix M M ℂ} (hρ : Measurable ρ) (hP : Measurable P) (hQ : Measurable Q)
    (bad : A → B → Prop) : Measurable fun t => rawBorn (ρ t) (P t) (Q t) bad := by
  classical
  unfold rawBorn
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  by_cases h : bad a b
  · simp only [ite_eq_left h, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ =>
        (((hP.eval (a := a)).eval_matrix (i := i.1) (j := j.1)).mul
          ((hQ.eval (a := b)).eval_matrix (i := i.2) (j := j.2))).mul
          (hρ.eval_matrix (i := j) (j := i)))
  · simp only [ite_eq_right h]
    exact measurable_const

variable [DecidableEq N] [DecidableEq M]

theorem rawBorn_bounds {ρ : Matrix (N × M) (N × M) ℂ}
    (hρ : ρ.PosSemidef) (hn : ρ.trace = 1)
    {P : A → Matrix N N ℂ} {Q : B → Matrix M M ℂ}
    (hP : Comparison.IsPOVM P) (hQ : Comparison.IsPOVM Q) (bad : A → B → Prop) :
    0 ≤ rawBorn ρ P Q bad ∧ rawBorn ρ P Q bad ≤ 1 := by
  classical
  have hpos (a b) : 0 ≤ ((P a ⊗ₖ Q b) * ρ).trace.re :=
    Comparison.re_trace_mul_nonneg ((hP.1 a).kronecker (hQ.1 b)) hρ
  have hk : (∑ a, ∑ b, P a ⊗ₖ Q b) = (∑ a, P a) ⊗ₖ (∑ b, Q b) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
    exact sum_comm
  have ht : ∑ a, ∑ b, ((P a ⊗ₖ Q b) * ρ).trace.re = 1 := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hk, hP.2, hQ.2,
      Matrix.one_kronecker_one, Matrix.one_mul, hn, Complex.one_re]
  unfold rawBorn
  refine ⟨sum_nonneg (fun a _ => sum_nonneg fun b _ => ?_), ?_⟩
  · split
    · exact hpos a b
    · exact le_rfl
  · rw [← ht]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => by
      split
      · exact le_rfl
      · exact hpos a b

section BlockEvents

omit [DecidableEq N] [DecidableEq M]

open FilterIteration

variable {X Sig : Type*} [Fintype X] [DecidableEq X] [Fintype Sig]
local notation "Density" => Matrix (N × M) (N × M) ℂ
local notation "LeftFamily" => Finset X → (X → Sig) → Matrix N N ℂ
local notation "RightFamily" => X → Sig → Matrix M M ℂ
local notation "LeftWord" => (X → Sig) → Matrix N N ℂ
local notation "RightWord" => (X → Sig) → Matrix M M ℂ

noncomputable def rawBlockLoss (ρ : Density) (μ : Finset X → ℝ)
    (A : LeftFamily) (B : RightFamily) : ℝ :=
  ∑ j : Finset X × X, queryWeight μ j * rawBorn ρ (A j.1) (B j.2) (fun g a => g j.2 ≠ a)

noncomputable def rawDecodeLeft (ρ : Density) (P : LeftWord) (B : RightFamily) : ℝ :=
  ∑ x, rawBorn ρ P (B x) (fun g a => g x ≠ a) / Fintype.card X

noncomputable def rawDecodeAgree (ρ : Density) (P : LeftWord) (Q : RightWord) : ℝ :=
  rawBorn ρ P Q (· ≠ ·)

noncomputable def rawDecodeWhole (ρ : Density) (μ : Finset X → ℝ)
    (A : LeftFamily) (Q : RightWord) : ℝ :=
  ∑ b, μ b * rawBorn ρ (A b) Q (fun g w => ∃ x ∈ b, g x ≠ w x)

variable {T : Type*} [TopologicalSpace T]

theorem continuous_rawBlockLoss (μ : Finset X → ℝ) {ρ : T → Density}
    {A : T → LeftFamily} {B : T → RightFamily}
    (hρ : Continuous ρ) (hA : Continuous A) (hB : Continuous B) :
    Continuous fun t => rawBlockLoss (ρ t) μ (A t) (B t) := by
  unfold rawBlockLoss
  exact continuous_finsetSum _ fun j _ => continuous_const.mul
    (continuous_rawBorn hρ ((continuous_apply j.1).comp hA)
      ((continuous_apply j.2).comp hB) _)

theorem continuous_rawDecodeLeft {ρ : T → Density} {P : T → LeftWord} {B : T → RightFamily}
    (hρ : Continuous ρ) (hP : Continuous P) (hB : Continuous B) :
    Continuous fun t => rawDecodeLeft (ρ t) (P t) (B t) := by
  unfold rawDecodeLeft
  exact continuous_finsetSum _ fun x _ =>
    (continuous_rawBorn hρ hP ((continuous_apply x).comp hB) _).div_const _

theorem continuous_rawDecodeAgree {ρ : T → Density} {P : T → LeftWord} {Q : T → RightWord}
    (hρ : Continuous ρ) (hP : Continuous P) (hQ : Continuous Q) :
    Continuous fun t => rawDecodeAgree (ρ t) (P t) (Q t) :=
  continuous_rawBorn hρ hP hQ _

theorem continuous_rawDecodeWhole (μ : Finset X → ℝ) {ρ : T → Density}
    {A : T → LeftFamily} {Q : T → RightWord}
    (hρ : Continuous ρ) (hA : Continuous A) (hQ : Continuous Q) :
    Continuous fun t => rawDecodeWhole (ρ t) μ (A t) (Q t) := by
  unfold rawDecodeWhole
  exact continuous_finsetSum _ fun b _ => continuous_const.mul
    (continuous_rawBorn hρ ((continuous_apply b).comp hA) hQ _)

end BlockEvents

end Papers.LowTotalDegree.BCSHalting
