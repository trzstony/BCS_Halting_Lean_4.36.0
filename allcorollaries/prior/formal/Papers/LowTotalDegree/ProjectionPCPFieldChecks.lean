module

public import Papers.LowTotalDegree.ProjectionPCPFieldSampler
public import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic

/-! Exact private-coin verifier checks and their common law. Bob's
question is never augmented with the sampled parameter or check number;
the predicate is evaluated under the original verifier's hidden draw. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldChecks

open Finset Polynomial
open BCSHalting LocalVerifierSampler CanonicalVerifierLines
open ProjectionPCPCurves ProjectionPCPFieldSampler
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable (C : Config F m ℓ q)

def jobAverage (f : Job F m ℓ → ℝ) : ℝ :=
  ((𝔼 l : Line F m, f (.inl l)) + (𝔼 j : Fin ℓ, 𝔼 w : Fin m → F, f (.inr (j, w)))) / 2

def lineAverage (f : Job F m ℓ → Line F s → F → ℝ) : ℝ :=
  jobAverage (fun j => 𝔼 l : Line F s, 𝔼 t : F, f j l t)

def curveAverage (f : Job F m ℓ → F → (Fin s → F) → ℝ) : ℝ :=
  jobAverage (fun j => 𝔼 t ∈ outerParameters C j, 𝔼 w : Fin s → F, f j t w)

def innerAverage (f : Job F m ℓ → F → (Fin s → F) → F → ℝ) : ℝ :=
  curveAverage C (fun j t w => 𝔼 u ∈ innerAllowed C j, f j t w u)

def fieldAverage (f₁ : Job F m ℓ → Line F s → F → ℝ)
    (f₂ : Job F m ℓ → F → (Fin s → F) → F → ℝ)
    (f₃ : Job F m ℓ → F → (Fin s → F) → ℝ) : ℝ :=
  (lineAverage f₁ + innerAverage C f₂ + curveAverage C f₃) / 3

/-- Each raw answer is a length-(4s+1) coefficient vector, so the
alphabet is a fixed finite type across all questions and checks.
Branch-specific legality is checked using the decoded polynomial. -/
abbrev Answer (F : Type) (s : ℕ) := Fin (4 * s + 1) → F

def decodeAnswer (a : Answer F s) : F[X] :=
  ∑ k, monomial k.val (a k)

omit [Fintype F] [DecidableEq F] in
theorem natDegree_decodeAnswer (a : Answer F s) : (decodeAnswer a).natDegree ≤ 4 * s := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_monomial_le _).trans (by omega)

omit [Fintype F] [DecidableEq F] in
theorem exists_decodeAnswer (P : F[X]) (hP : P.natDegree ≤ 4 * s) :
    ∃ a : Answer F s, decodeAnswer a = P := by
  refine ⟨fun k => P.coeff k.val, ?_⟩
  have h : P.natDegree < 4 * s + 1 := by omega
  rw [decodeAnswer, Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i))]
  exact (P.as_sum_range' _ h).symm

def clauseOK (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (P : F[X]) : Bool :=
  match j with
  | .inl _ => true
  | .inr (i, _) => decide (∃ k : Fin 3, read (P.eval (C.innerNodes k.succ)) = sign i k)

def lineAccept (p : Answer F s) (t b : F) : Bool :=
  decide ((decodeAnswer p).natDegree ≤ s ∧ (decodeAnswer p).eval t = b)

def curveAccept (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (p : Answer F s) (u b : F) : Bool :=
  decide ((decodeAnswer p).natDegree ≤ innerCount j * s ∧ (decodeAnswer p).eval u = b) &&
    clauseOK C read sign j (decodeAnswer p)

def innerAccept (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (p : Answer F s) (u b : F) : Bool :=
  curveAccept C read sign j p u b

def outerAccept (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (p : Answer F s) (b : F) : Bool :=
  curveAccept C read sign j p (C.innerNodes 0) b

theorem curveAccept_iff (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (p : Answer F s) (u b : F) :
    curveAccept C read sign j p u b = true ↔
      (decodeAnswer p).natDegree ≤ innerCount j * s ∧ (decodeAnswer p).eval u = b ∧
        clauseOK C read sign j (decodeAnswer p) = true := by
  simp [curveAccept, and_assoc]

end Papers.LowTotalDegree.ProjectionPCPFieldChecks
