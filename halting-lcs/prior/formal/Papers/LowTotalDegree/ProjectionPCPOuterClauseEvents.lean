module

public import Papers.LowTotalDegree.ProjectionPCPOuterClauseCollision
public import Papers.LowTotalDegree.ProjectionPCPClauseBudget
import Mathlib.Tactic

/-! Transfer the original clause predicate at the three omitted nodes
from the job-only inner decoder to the global outer decoder. The
outer decoder is tested against exactly the original row indices. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPOuterClauseEvents

open Finset Matrix Polynomial Cslib.Quantum EndToEnd
open BCSHalting RecoveryDistance
open ProjectionPCPFieldSampler ProjectionPCPFieldCurves ProjectionPCPFirstLineDecode
open ProjectionPCPClauseEvents ProjectionPCPFirstCurveCollision ProjectionPCPSecondLineDecode
open ProjectionPCPOuterClauseChain ProjectionPCPOuterClauseCollision ProjectionPCPClauseBudget
open scoped BigOperators ComplexOrder Kronecker

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Outer" => (Fin m → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def globalClauseOK (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) (i : Fin ℓ)
    (g : Outer → F) : Bool :=
  decide (∃ k : Fin 3, read (g (C.clausePoints i k)) = signs i k)

theorem clause_agrees_of_poly_eq (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (i : Fin ℓ) (w : Outer) (f : Pt → F) (g : Outer → F)
    (hf : f ∈ code F s s) (hg : g ∈ code F m (outerDegree s))
    (he : innerPoly f = outerPoly C s i w g) :
    wordClauseOK C read signs (.inr (i, w)) f = globalClauseOK C read signs i g := by
  have h (k : Fin 3) : f (moment s (C.outerNodes k)) = g (C.clausePoints i k) := by
    have hk := congrArg (fun p : F[X] => p.eval (C.outerNodes k)) he
    rwa [innerPoly_eval hf, outerPoly_eval C hg, outer_clause_node] at hk
  simp_rw [wordClauseOK, globalClauseOK, h]

def rightMass {B : Type} [Fintype B] (ρ : Density) (N : POVM B κ) (b : B) : ℝ :=
  (((1 : Matrix ι ι ℂ) ⊗ₖ N.effect b) * ρ).trace.re

open scoped Classical in
theorem prob_eq_rightMass {A B : Type} [Fintype A] [Fintype B]
    (ρ : Density) (M : POVM A ι) (N : POVM B κ) (bad : B → Prop) :
    MixedBlock.prob ρ M N (fun _ b => bad b) = ∑ b, if bad b then rightMass ρ N b else 0 := by
  unfold MixedBlock.prob
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : bad b
  · simp only [hb, ite_true, ← Complex.re_sum, ← trace_sum, ← sum_mul, rightMass]
    have h :
        (∑ a, M.effect a ⊗ₖ N.effect b) = (1 : Matrix ι ι ℂ) ⊗ₖ N.effect b := by
      calc
        _ = (∑ a, M.effect a) ⊗ₖ N.effect b :=
          (map_sum ((Matrix.kroneckerBilinear (R := ℂ)).flip (N.effect b)) _ _).symm
        _ = _ := by rw [M.sum_effect]
    rw [h]
  · simp [hb]

theorem rightMass_nonneg {B : Type} [Fintype B]
    (ρ : Density) (hρ : ρ.PosSemidef) (N : POVM B κ) (b : B) :
    0 ≤ rightMass ρ N b := by
  exact Comparison.re_trace_mul_nonneg ((Matrix.PosSemidef.one).kronecker (N.posSemidef b)) hρ

theorem rightMass_sum {B : Type} [Fintype B]
    (ρ : Density) (hρ : ρ.trace = 1) (N : POVM B κ) :
    ∑ b, rightMass ρ N b = 1 := by
  simp only [rightMass, ← Complex.re_sum, ← trace_sum, ← sum_mul]
  have h :
      (∑ b, (1 : Matrix ι ι ℂ) ⊗ₖ N.effect b) = 1 := by
    calc
      _ = (1 : Matrix ι ι ℂ) ⊗ₖ (∑ b, N.effect b) :=
        (map_sum (Matrix.kroneckerBilinear (R := ℂ) (1 : Matrix ι ι ℂ)) _ _).symm
      _ = _ := by rw [N.sum_effect, Matrix.one_kronecker_one]
  rw [h, one_mul, hρ, Complex.one_re]

def globalClauseFailure (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (B : POVM (Outer → F) κ) (i : Fin ℓ) : ℝ :=
  ∑ g, if globalClauseOK C read signs i g = false then rightMass S.state B g else 0

theorem global_clause_failure_le (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (P : Job F m ℓ → POVM (Pt → F) ι) (Q : Job F m ℓ → POVM (Pt → F) κ)
    (B : POVM (Outer → F) κ)
    (hP : ∀ j f, f ∉ code F s s → (P j).effect f = 0)
    (hB : ∀ g, g ∉ code F m (outerDegree s) → B.effect g = 0)
    (i : Fin ℓ) (w : Outer) :
    globalClauseFailure C S read signs B i ≤
      MixedBlock.prob S.state (P (.inr (i, w))) (Q (.inr (i, w)))
        (fun f _ => wordClauseOK C read signs (.inr (i, w)) f = false) +
        finalPolyMismatch C S P B i w := by
  let j : Job F m ℓ := .inr (i, w)
  let badOuter (g : Outer → F) := globalClauseOK C read signs i g = false
  let badInner (f : Pt → F) := wordClauseOK C read signs j f = false
  let mismatch (f : Pt → F) (g : Outer → F) := innerPoly f ≠ outerPoly C s i w g
  have h := Tuple.prob_mono_supported S.positive (P j) B (bad := fun _ g => badOuter g)
    (worse := fun f g => badInner f ∨ mismatch f g) fun f g hf hg hBad => by
      by_cases he : innerPoly f = outerPoly C s i w g
      · have hfc : f ∈ code F s s := by by_contra e; exact hf (hP _ _ e)
        have hgc : g ∈ code F m (outerDegree s) := by by_contra e; exact hg (hB _ e)
        exact Or.inl (by
          change wordClauseOK C read signs (.inr (i, w)) f = false
          rw [clause_agrees_of_poly_eq C read signs i w f g hfc hgc he]
          exact hBad)
      · exact Or.inr he
  have h' := prob_union_le S.positive (P j) B (bad := fun f g => badInner f ∨ mismatch f g)
    (bad₁ := fun f _ => badInner f) (bad₂ := mismatch) fun _ _ h => h
  rw [prob_left_marginal S.state (P j) B (Q j) badInner] at h'
  rw [prob_eq_rightMass S.state (P j) B badOuter] at h
  have hl : globalClauseFailure C S read signs B i =
      ∑ b, @ite ℝ (badOuter b) (Classical.propDecidable _) (rightMass S.state B b) 0 := by
    unfold globalClauseFailure
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : globalClauseOK C read signs i b = false <;> simp [hb, badOuter]
  rw [hl]
  exact h.trans h'

end Papers.LowTotalDegree.ProjectionPCPOuterClauseEvents
