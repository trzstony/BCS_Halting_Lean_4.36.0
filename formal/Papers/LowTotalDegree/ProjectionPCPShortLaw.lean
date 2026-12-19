module

public import Papers.LowTotalDegree.ProjectionPCPShortVerifier
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic

/-! Real-valued averages under a finite hidden sample. The law indexes
occurrences, so repeated constraints are not discarded. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortLaw

open Finset ProjectionPCPShortTables ProjectionPCPShortVerifier
open scoped BigOperators

variable {Ω : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  normalized : ∑ x, mass x = 1

def Law.average (μ : Law Ω) (f : Ω → ℝ) : ℝ := ∑ x, μ.mass x * f x

theorem Law.average_mono (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))

theorem Law.average_const (μ : Law Ω) (c : ℝ) : μ.average (fun _ => c) = c := by
  rw [Law.average, ← sum_mul, μ.normalized, one_mul]

theorem Law.average_nonneg (μ : Law Ω) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.average f := by
  rw [← μ.average_const 0]
  exact μ.average_mono h

theorem Law.average_add (μ : Law Ω) (f g : Ω → ℝ) :
    μ.average (fun x => f x + g x) = μ.average f + μ.average g := by
  simp only [Law.average, mul_add, sum_add_distrib]

theorem Law.average_scale (μ : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.average (fun x => c * f x) = c * μ.average f := by
  unfold Law.average
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Finite-support samplers can act on an infinite question type. This
interface needs just the linear positive averaging laws. -/
structure Average (V : Type) where
  average : (V → ℝ) → ℝ
  mono : Monotone average
  const : ∀ c, average (fun _ => c) = c
  add : ∀ f g, average (fun x => f x + g x) = average f + average g
  scale : ∀ c f, average (fun x => c * f x) = c * average f

def Law.toAverage (μ : Law Ω) : Average Ω where
  average := μ.average
  mono _ _ := μ.average_mono
  const := μ.average_const
  add := μ.average_add
  scale := μ.average_scale

variable {Name : Type} {I : Name → Type}

def endpointMean (left right : Name) (f : Name → ℝ) : ℝ := (f left + f right) / 2

def occurrenceMean (c : Constraint I) (f : Coordinate I → ℝ) : ℝ :=
  𝔼 k : Fin c.kind.arity, f (c.position k)

/-- An occurrence chooses one of the original two endpoint names; irrespective
of the predicate weights, it can bias the name marginal by at most two. -/
theorem occurrenceName_le (c : Constraint I) (left right : Name)
    (hNames : ∀ k, (c.position k).1 = left ∨ (c.position k).1 = right)
    (f : Name → ℝ) (hf : ∀ i, 0 ≤ f i) :
    occurrenceMean c (fun x => f x.1) ≤ 2 * endpointMean left right f := by
  have h (k : Fin c.kind.arity) : f (c.position k).1 ≤ f left + f right := by
    rcases hNames k with h | h
    · rw [h]; exact le_add_of_nonneg_right (hf right)
    · rw [h]; exact le_add_of_nonneg_left (hf left)
  have hs : 0 < c.kind.arity := by cases c.kind <;> norm_num [Kind.arity]
  let _ : Nonempty (Fin c.kind.arity) := ⟨⟨0, hs⟩⟩
  calc
    _ ≤ (𝔼 _k : Fin c.kind.arity, (f left + f right)) := by
      simp only [occurrenceMean, Fintype.expect_eq_sum_div_card]
      exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => h k) (Nat.cast_nonneg _)
    _ = _ := by rw [Fintype.expect_const]; unfold endpointMean; ring

/-- All three constraint types have at most three slots. -/
theorem occurrenceSum_le (c : Constraint I) (f : Coordinate I → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ k : Fin c.kind.arity, f (c.position k)) ≤ 3 * occurrenceMean c f := by
  unfold occurrenceMean
  rw [← Fintype.card_mul_expect]
  apply mul_le_mul_of_nonneg_right
  · simp only [Fintype.card_fin]
    cases c.kind <;> norm_num
  · rw [Fintype.expect_eq_sum_div_card]
    exact div_nonneg (sum_nonneg fun k _ => hf (c.position k)) (Nat.cast_nonneg _)

end Papers.LowTotalDegree.ProjectionPCPShortLaw
