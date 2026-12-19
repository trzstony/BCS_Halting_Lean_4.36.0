module

public import Papers.LowTotalDegree.RevisedTensor.PairLawBridge
public import Papers.LowTotalDegree.Comparison
import Mathlib.Tactic

/-! Averaged point POVMs constructed from actual block effects. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {S Q G A N : Type*} [Fintype S] [Fintype Q] [Fintype G] [Fintype A] [Fintype N]

open scoped Classical in
noncomputable def evaluatedEffect (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (s : S) (x : Q) (a : A) : Matrix N N ℂ :=
  ∑ g ∈ univ.filter (fun g => f s x g = a), B s g

omit [Fintype S] [Fintype Q] [Fintype N] in
open scoped Classical in
theorem evaluatedEffect_povm (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s)) (s : S) (x : Q) :
    Comparison.IsPOVM (evaluatedEffect f B s x) := by
  refine ⟨fun a => Matrix.posSemidef_sum _ fun g _ => (hB s).1 g, ?_⟩
  simp only [evaluatedEffect, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true, (hB s).2]

noncomputable def averagedEffect (l : CommonBlockLaw S Q)
    (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (x : Q) (a : A) : Matrix N N ℂ :=
  ((l.point x)⁻¹ : ℝ) • (∑ s, (l.marginal s x) • evaluatedEffect f B s x a)

omit [Fintype A] [Fintype N] in
open scoped Classical in
theorem averagedEffect_rule (l : CommonBlockLaw S Q)
    (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hp : ∀ x, 0 < l.point x) (x : Q) (a : A) :
    (∑ s, (l.marginal s x : ℂ) •
      ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) =
        (l.point x : ℂ) • averagedEffect l f B x a := by
  change (∑ s, (l.marginal s x) • evaluatedEffect f B s x a) = _
  change _ = l.point x • averagedEffect l f B x a
  rw [averagedEffect, smul_smul, mul_inv_cancel₀ (hp x).ne', one_smul]

omit [Fintype N] in
open scoped Classical in
theorem averagedEffect_povm [Finite N] (l : CommonBlockLaw S Q)
    (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s)) (hp : ∀ x, 0 < l.point x) (x : Q) :
    Comparison.IsPOVM (averagedEffect l f B x) := by
  let _ := Fintype.ofFinite N
  refine ⟨fun a => ?_, ?_⟩
  · exact (Matrix.posSemidef_sum _ fun s _ => ((evaluatedEffect_povm f B hB s x).1 a).smul
      (l.marginal_nonneg s x)).smul (inv_nonneg.mpr (l.point_nonneg x))
  · simp only [averagedEffect, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, (evaluatedEffect_povm f B hB _ x).2, ← Finset.sum_smul,
      l.marginal_point, smul_smul, inv_mul_cancel₀ (hp x).ne', one_smul]


variable {H I : Type*} [Fintype H] [Fintype I]

omit [Fintype A] in
theorem average_trace_moment (l : CommonBlockLaw S Q)
    (f : S → Q → G → A) (B : S → G → Matrix N N ℂ) (hp : ∀ x, 0 < l.point x)
    (Z : Matrix N H ℂ) (P : Q → I → Matrix H H ℂ) (a : Q → I → A) :
    (∑ x, l.point x * ∑ i, (Zᴴ * averagedEffect l f B x (a x i) * Z * P x i).trace.re) =
      ∑ s, ∑ x, l.marginal s x *
        ∑ i, (Zᴴ * evaluatedEffect f B s x (a x i) * Z * P x i).trace.re := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he (s : S) :
      (l.marginal s x) * (Zᴴ * evaluatedEffect f B s x (a x i) * Z * P x i).trace.re =
      (Zᴴ * ((l.marginal s x : ℂ) • evaluatedEffect f B s x (a x i)) * Z * P x i).trace.re := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  simp only [he, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have h := averagedEffect_rule l f B hp x (a x i)
  change (∑ s, (l.marginal s x : ℂ) • evaluatedEffect f B s x (a x i)) = _ at h
  rw [h]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

end Papers.LowTotalDegree.RevisedTensor
