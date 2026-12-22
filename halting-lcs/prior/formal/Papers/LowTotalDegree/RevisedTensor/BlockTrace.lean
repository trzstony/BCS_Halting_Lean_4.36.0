module

public import Papers.LowTotalDegree.RevisedTensor.AverageEffects
public import Papers.LowTotalDegree.RevisedTensor.LinearTable
import Mathlib.Tactic

/-! Trace formulas for the original block experiments. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder

variable {S X G A I N H P : Type*} [Fintype S] [Fintype X] [Fintype G] [Fintype I]
  [Fintype N] [Fintype H]

omit [Fintype S] [Fintype X] in
open scoped Classical in
theorem evaluated_trace (f : S → X → G → A) (B : S → G → Matrix N N ℂ)
    (Z : Matrix N H ℂ) (s : S) (x : X) (a : A) (K : Matrix H H ℂ) :
    (Zᴴ * evaluatedEffect f B s x a * Z * K).trace.re =
      ∑ g, if f s x g = a then (Zᴴ * B s g * Z * K).trace.re else 0 := by
  simp only [evaluatedEffect, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum, Finset.sum_filter]
  exact sum_congr rfl fun g _ => by by_cases h : f s x g = a <;> simp [h]

omit [Fintype S] [Fintype X] in
theorem mass_marginal [DecidableEq N] (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s)) (Z : Matrix N H ℂ) (s : S)
    (K : Matrix H H ℂ) :
    ∑ g, (Zᴴ * B s g * Z * K).trace.re = (Zᴴ * Z * K).trace.re := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul,
    ← Matrix.mul_sum, (hB s).2, Matrix.mul_one]

omit [Fintype S] [Fintype X] in
theorem mass_total [DecidableEq N] [DecidableEq H] (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s)) (Z : Matrix N H ℂ) (s : S)
    (K : I → Matrix H H ℂ) (hK : Comparison.IsPOVM K) :
    ∑ i, ∑ g, (Zᴴ * B s g * Z * K i).trace.re = (Zᴴ * Z).trace.re := by
  simp only [mass_marginal B hB, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    hK.2, Matrix.mul_one]

open scoped Classical in
noncomputable def blockError (l : CommonBlockLaw S X) (f : S → X → G → A)
    (B : S → G → Matrix N N ℂ) (Z : Matrix N H ℂ) (K : X → I → Matrix H H ℂ)
    (a : X → I → A) : ℝ :=
  ∑ s, ∑ x, l.marginal s x *
    ∑ i, ∑ g, if f s x g ≠ a x i then (Zᴴ * B s g * Z * K x i).trace.re else 0

open scoped Classical in
theorem blockError_eq [DecidableEq N] [DecidableEq H]
    (l : CommonBlockLaw S X) (f : S → X → G → A)
    (B : S → G → Matrix N N ℂ) (hB : ∀ s, Comparison.IsPOVM (B s))
    (hp : ∀ x, 0 < l.point x) (Z : Matrix N H ℂ) (K : X → I → Matrix H H ℂ)
    (hK : ∀ x, Comparison.IsPOVM (K x)) (a : X → I → A) :
    blockError l f B Z K a = (Zᴴ * Z).trace.re -
      ∑ x, l.point x *
        ∑ i, (Zᴴ * averagedEffect l f B x (a x i) * Z * K x i).trace.re := by
  rw [average_trace_moment l f B hp]
  have he (s : S) (x : X) : (∑ i, ∑ g, if f s x g ≠ a x i then
      (Zᴴ * B s g * Z * K x i).trace.re else 0) =
      (Zᴴ * Z).trace.re -
        ∑ i, (Zᴴ * evaluatedEffect f B s x (a x i) * Z * K x i).trace.re := by
    rw [← mass_total B hB Z s (K x) (hK x), ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [evaluated_trace, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun g _ => by by_cases h : f s x g = a x i <;> simp [h]
  have ht : (∑ s, ∑ x, l.marginal s x * (Zᴴ * Z).trace.re) = (Zᴴ * Z).trace.re := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, l.marginal_point, l.point_total, one_mul]
  simp only [blockError, he, mul_sub, Finset.sum_sub_distrib, ht]

open scoped Classical in
theorem pointError_eq [Fintype A] [DecidableEq N] [DecidableEq H]
    (l : CommonBlockLaw S X) (f : S → X → G → A)
    (B : S → G → Matrix N N ℂ) (hB : ∀ s, Comparison.IsPOVM (B s))
    (hp : ∀ x, 0 < l.point x) (Z : Matrix N H ℂ) (K : X → A → Matrix H H ℂ)
    (hK : ∀ x, Comparison.IsPOVM (K x)) :
    blockError l f B Z K (fun _ a => a) =
      rectPointLoss l.point (averagedEffect l f B) Z K :=
  blockError_eq l f B hB hp Z K hK (fun _ a => a)

open scoped Classical in
theorem tableError_eq [DecidableEq N] [DecidableEq H]
    (l : CommonBlockLaw S X) (f : S → X → G → A)
    (B : S → G → Matrix N N ℂ) (hB : ∀ s, Comparison.IsPOVM (B s))
    (hp : ∀ x, 0 < l.point x) (Z : Matrix N H ℂ) (K : I → Matrix H H ℂ)
    (hK : Comparison.IsPOVM K) (a : I → X → A) :
    blockError l f B Z (fun _ => K) (fun x i => a i x) = (Zᴴ * Z).trace.re -
      ∑ i, rectTableScore l.point (averagedEffect l f B) Z (a i) (K i) := by
  rw [blockError_eq l f B hB hp Z (fun _ => K) (fun _ => hK)]
  simp only [rectTableScore, Finset.mul_sum]
  rw [Finset.sum_comm]

end Papers.LowTotalDegree.RevisedTensor
