module

public import Papers.LowTotalDegree.BCSHalting.CVYFullCornerWord
import Mathlib.Tactic

/-! Averaging the exact CVY corner-word error using the generator occurrence law. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullRelatorAveraging

open Matrix Finset CornerWordTransport CVYFullCornerWord
open scoped Matrix.Norms.Frobenius

variable {n S R : Type} [Fintype n] [DecidableEq n] [Fintype S] [DecidableEq S] [Fintype R]
local notation "M" => Matrix n n ℂ

def occurrences (s : S) (r : List (S × Bool)) : ℕ := (r.map Prod.fst).count s

theorem occurrence_expansion (r : List (S × Bool)) (ell : S → ℝ) :
    (r.map fun a => ell a.1).sum = ∑ s, (occurrences s r : ℝ) * ell s := by
  calc
    _ = ((r.map Prod.fst).map ell).sum := by rw [List.map_map]; rfl
    _ = ∑ s ∈ (r.map Prod.fst).toFinset, ((r.map Prod.fst).count s : ℝ) * ell s := by
      simpa only [nsmul_eq_mul] using Finset.sum_list_map_count (r.map Prod.fst) ell
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      rw [List.count_eq_zero_of_not_mem (fun hh => hs (List.mem_toFinset.mpr hh)),
        Nat.cast_zero, zero_mul]

theorem occurrence_average_le (words : R → List (S × Bool)) (μ : S → ℝ) (ν : R → ℝ)
    (L : ℕ) (ell : S → ℝ) (he : ∀ s, 0 ≤ ell s)
    (hDom : ∀ s, (∑ r, ν r * (occurrences s (words r) : ℝ)) ≤ 2 * (L : ℝ) * μ s) :
    (∑ r, ν r * ((words r).map fun a => ell a.1).sum) ≤
      2 * (L : ℝ) * ∑ s, μ s * ell s := by
  simp only [occurrence_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  have h := mul_le_mul_of_nonneg_right (hDom s) (he s)
  rw [Finset.sum_mul] at h
  simpa only [mul_assoc] using h

theorem signed_relator_mean (U : S → unitary M) (P : M)
    (hP : P.IsHermitian) (hPP : P * P = P)
    (words : R → List (S × Bool)) (μ : S → ℝ) (ν : R → ℝ) (hν : ∀ r, 0 ≤ ν r)
    (L : ℕ) (hL : ∀ r, (words r).length ≤ L)
    (hDom : ∀ s, (∑ r, ν r * (occurrences s (words r) : ℝ)) ≤ 2 * (L : ℝ) * μ s) :
    ∃ B : S → CornerUnitary P,
      (∑ r, ν r * ‖(word hP hPP (signedCorner hP B) (words r)).val - P‖ ^ 2) ≤
        2 * (∑ r, ν r * ‖((((words r).map (signedUnitary U)).prod : M) - 1) * P‖ ^ 2) +
          8 * (L : ℝ) ^ 2 * ∑ s, μ s * ‖(1 - P) * (U s : M) * P‖ ^ 2 := by
  obtain ⟨B, hB⟩ := exists_signed_polars U P hP hPP
  refine ⟨B, ?_⟩
  let ell (s : S) := ‖(1 - P) * (U s : M) * P‖ ^ 2
  let z (r : R) := ‖((((words r).map (signedUnitary U)).prod : M) - 1) * P‖ ^ 2
  let e (r : R) := ((words r).map fun a => ell a.1).sum
  have hW (r : R) : ‖(word hP hPP (signedCorner hP B) (words r)).val - P‖ ^ 2 ≤
      2 * z r + 4 * (L : ℝ) * e r :=
    relator_error_le hP hPP (signedUnitary U) (signedCorner hP B) (fun a => ell a.1)
      hB (words r) L (hL r)
  have hA := occurrence_average_le words μ ν L ell (fun _ => sq_nonneg _) hDom
  calc
    _ ≤ ∑ r, ν r * (2 * z r + 4 * (L : ℝ) * e r) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hW r) (hν r)
    _ = 2 * (∑ r, ν r * z r) + (4 * (L : ℝ)) * ∑ r, ν r * e r := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun r _ => by ring
    _ ≤ 2 * (∑ r, ν r * z r) + (4 * (L : ℝ)) * (2 * (L : ℝ) * ∑ s, μ s * ell s) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (by positivity))
    _ = _ := by
      change 2 * (∑ r, ν r * z r) + (4 * (L : ℝ)) * (2 * (L : ℝ) * ∑ s, μ s * ell s) =
        2 * (∑ r, ν r * z r) + 8 * (L : ℝ) ^ 2 * ∑ s, μ s * ell s
      ring

end Papers.LowTotalDegree.BCSHalting.CVYFullRelatorAveraging
