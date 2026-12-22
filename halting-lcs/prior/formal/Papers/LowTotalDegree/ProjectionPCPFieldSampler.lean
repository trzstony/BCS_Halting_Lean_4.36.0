module

public import Papers.LowTotalDegree.ProjectionPCPFieldCurves
public import Papers.LowTotalDegree.ProjectionPCPLineLaw
import Mathlib.Tactic

/-! The actual questions for the field verifier. The line and clause
jobs share question names across checks. In particular no check label
is sent to Bob for an inner point, and checks 2 and 3 use the identical
Alice question. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldSampler

open Finset Polynomial
open BCSHalting LocalVerifierSampler
open ProjectionPCPCurves ProjectionPCPFieldCurves ProjectionPCPLineLaw
open scoped BigOperators

structure Config (F : Type) (m ℓ q : ℕ) where
  labels : F ≃ Fin q
  clausePoints : Fin ℓ → Fin 3 → Fin m → F
  outerNodes : Fin 3 → F
  outerInjective : Function.Injective outerNodes
  innerNodes : Fin 4 → F
  innerInjective : Function.Injective innerNodes

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}

abbrev Job (F : Type) [Field F] [Fintype F] [DecidableEq F] (m ℓ : ℕ) :=
  Line F m ⊕ (Fin ℓ × (Fin m → F))

variable (C : Config F m ℓ q)

def outerCurve : Job F m ℓ → Fin m → F[X]
  | .inl l => polynomial C.labels l
  | .inr (j, w) => curve C.outerNodes (C.clausePoints j) w

def outerParameters : Job F m ℓ → Finset F
  | .inl _ => univ
  | .inr _ => outside C.outerNodes

def outerPoint (j : Job F m ℓ) (t : F) : Fin m → F :=
  fun i => (outerCurve C j i).eval t

theorem outer_line (l : Line F m) (t : F) :
    outerPoint C (.inl l) t = CanonicalVerifierLines.point C.labels l t :=
  eval_polynomial C.labels l t

theorem outer_clause_node (j : Fin ℓ) (w : Fin m → F) (i : Fin 3) :
    outerPoint C (.inr (j, w)) (C.outerNodes i) = C.clausePoints j i :=
  point_at_node C.outerNodes C.outerInjective (C.clausePoints j) w i

theorem outer_clause_uniform (hRoom : 3 < Fintype.card F) (j : Fin ℓ) (f : (Fin m → F) → ℝ) :
    (𝔼 t ∈ outside C.outerNodes, 𝔼 w : Fin m → F, f (outerPoint C (.inr (j, w)) t)) =
      𝔼 x : Fin m → F, f x :=
  expect_outside_point C.outerNodes C.outerInjective hRoom (C.clausePoints j) f

def innerCount : Job F m ℓ → ℕ
  | .inl _ => 1
  | .inr _ => 4

def innerParameters (j : Job F m ℓ) : Fin (innerCount j) → F :=
  match j with
  | .inl _ => fun _ => C.innerNodes 0
  | .inr _ => C.innerNodes

theorem innerParameters_injective (j : Job F m ℓ) :
    Function.Injective (innerParameters C j) := by
  cases j
  · change Function.Injective (fun _ : Fin 1 => C.innerNodes 0)
    intro i k _
    exact Subsingleton.elim i k
  · exact C.innerInjective

def innerTargets (j : Job F m ℓ) (t : F) : Fin (innerCount j) → Fin s → F :=
  match j with
  | .inl _ => fun _ => moment s t
  | .inr _ => innerClausePoints C.outerNodes t

def firstInnerIndex (j : Job F m ℓ) : Fin (innerCount j) :=
  match j with
  | .inl _ => ⟨0, by change 0 < 1; decide⟩
  | .inr _ => ⟨0, by change 0 < 4; decide⟩

theorem innerParameters_first (j : Job F m ℓ) :
    innerParameters C j (firstInnerIndex j) = C.innerNodes 0 := by
  cases j <;> rfl

theorem innerTargets_first (j : Job F m ℓ) (t : F) :
    innerTargets (s := s) C j t (firstInnerIndex j) = moment s t := by
  cases j <;> rfl

def innerCurve (j : Job F m ℓ) (t : F) (w : Fin s → F) : Fin s → F[X] :=
  curve (innerParameters C j) (innerTargets C j t) w

def innerPoint (j : Job F m ℓ) (t : F) (w : Fin s → F) (u : F) : Fin s → F :=
  point (innerParameters C j) (innerTargets C j t) w u

def innerAllowed (j : Job F m ℓ) : Finset F :=
  outside (innerParameters C j)

set_option maxHeartbeats 650000 in
-- Instantiate the generic noise law at the job-dependent number of nodes.
theorem inner_point_uniform (hRoom : 4 < Fintype.card F)
    (j : Job F m ℓ) (t : F) (f : (Fin s → F) → ℝ) :
    (𝔼 u ∈ innerAllowed C j, 𝔼 w : Fin s → F, f (innerPoint C j t w u)) =
      𝔼 z : Fin s → F, f z := by
  have hN : innerCount j < Fintype.card F := by
    cases j
    · exact (by decide : 1 ≤ 4).trans_lt hRoom
    · exact hRoom
  exact expect_outside_point _ (innerParameters_injective C j) hN (innerTargets C j t) f

/-- Only supported pairs are drawn. Line Alice has the job and line,
whereas curve Alice has the job, parameter, and actual curve polynomial. -/
abbrev AliceQuestion (F : Type) [Field F] [Fintype F] [DecidableEq F] (m ℓ s : ℕ) :=
  (Job F m ℓ × Line F s) ⊕ (Job F m ℓ × F × (Fin s → F[X]))

abbrev BobQuestion (F : Type) [Field F] [Fintype F] [DecidableEq F] (m ℓ s : ℕ) :=
  (Job F m ℓ × (Fin s → F)) ⊕ (Fin m → F)

def lineQuestions (j : Job F m ℓ) (l : Line F s) (z : Fin s → F) :
    AliceQuestion F m ℓ s × BobQuestion F m ℓ s :=
  (.inl (j, l), .inl (j, z))

def curveQuestion (j : Job F m ℓ) (t : F) (w : Fin s → F) : AliceQuestion F m ℓ s :=
  .inr (j, t, innerCurve C j t w)

def innerQuestions (j : Job F m ℓ) (t : F) (w : Fin s → F) (u : F) :
    AliceQuestion F m ℓ s × BobQuestion F m ℓ s :=
  (curveQuestion C j t w, .inl (j, innerPoint C j t w u))

def outerQuestions (j : Job F m ℓ) (t : F) (w : Fin s → F) :
    AliceQuestion F m ℓ s × BobQuestion F m ℓ s :=
  (curveQuestion C j t w, .inr (outerPoint C j t))

theorem inner_outer_same_alice (j : Job F m ℓ) (t : F) (w : Fin s → F) (u : F) :
    (innerQuestions C j t w u).1 = (outerQuestions C j t w).1 := rfl

end Papers.LowTotalDegree.ProjectionPCPFieldSampler
