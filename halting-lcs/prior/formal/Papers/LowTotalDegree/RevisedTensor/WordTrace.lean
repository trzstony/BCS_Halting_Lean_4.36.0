module

public import Papers.LowTotalDegree.RevisedTensor.BlockTrace
public import Papers.LowTotalDegree.TracialSignDecoding
import Mathlib.Tactic

/-! Identification of the table trace statistic with the original Born experiments. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset TracialSignDecoding
open scoped ComplexOrder

variable {X A G I N H : Type} [Fintype X] [DecidableEq X] [DecidableEq A]
  [Fintype G] [Fintype I] [Fintype N] [Fintype H]

omit [Fintype X] [DecidableEq X] in
theorem wordDist_card (s : Finset X) (u v : X → A) :
    wordDist s u v = ((s.filter fun x => u x ≠ v x).card : ℝ) / s.card := by
  classical
  unfold wordDist mismatch
  have he (x : X) : (1 / (s.card : ℝ)) * (if u x = v x then 0 else 1) =
      if u x ≠ v x then 1 / (s.card : ℝ) else 0 := by
    by_cases hx : u x = v x <;> simp [hx]
  simp only [he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

open scoped Classical in
theorem blockError_wordError {μ : Finset X → ℝ} (hl : IsPairLaw μ)
    (tag : Finset X → G → X → A) (B : Finset X → G → Matrix N N ℂ)
    (Z : Matrix N H ℂ) (K : I → Matrix H H ℂ) (a : I → X → A) :
    blockError (fromDistinctPairs hl) (fun s x g => tag s g x) B Z
        (fun _ => K) (fun x i => a i x) =
      wordError μ (fun s i g => (Zᴴ * B s g * Z * K i).trace.re) tag a := by
  let u (s : Finset X) (x : X) (g : G) (i : I) :=
    μ s * (1 / (s.card : ℝ)) * (mismatch (a i x) (tag s g x) *
      (Zᴴ * B s g * Z * K i).trace.re)
  calc
    _ = ∑ s : Finset X, ∑ x ∈ s, ∑ i, ∑ g, u s x g i := by
      unfold blockError
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_subset (subset_univ s) (fun x _ hx => by
        change pointMarginal μ s x * _ = _
        simp [pointMarginal, hx])]
      refine sum_congr rfl fun x hx => ?_
      change pointMarginal μ s x * _ = _
      simp only [pointMarginal, hx, ite_true, Finset.mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
      by_cases he : tag s g x = a i x
      · simp [u, mismatch, he]
      · simp [u, mismatch, he, Ne.symm he]
    _ = ∑ s : Finset X, ∑ i, ∑ x ∈ s, ∑ g, u s x g i :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ s : Finset X, ∑ x ∈ s, ∑ g, u s x g i := sum_comm
    _ = ∑ i, ∑ s : Finset X, ∑ g, ∑ x ∈ s, u s x g i :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [wordError, wordDist, Finset.mul_sum, u]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring

end Papers.LowTotalDegree.RevisedTensor
