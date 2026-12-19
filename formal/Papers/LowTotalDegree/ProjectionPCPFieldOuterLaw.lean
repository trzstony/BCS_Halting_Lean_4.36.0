module

public import Papers.LowTotalDegree.ProjectionPCPFieldChecks
import Mathlib.Tactic

/-! The outer point marginal is uniform in each branch separately,
with clause labels and repetitions retained by the exact indexed law. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldOuterLaw

open Finset EndToEnd DiagonalSampling
open BCSHalting LocalVerifierSampler
open ProjectionPCPLineLaw ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q : ℕ}
variable (C : Config F m ℓ q)

theorem outer_line_expect (hm : 0 < m) (f : (Fin m → F) → ℝ) :
    (𝔼 l : Line F m, 𝔼 t : F, f (outerPoint C (.inl l) t)) =
      𝔼 x : Fin m → F, f x := by
  simp_rw [outer_line C, uniform_parameter C.labels]
  rw [← uniform_line_point hm f, Fintype.expect_eq_sum_div_card, Fintype.card_coe]
  unfold uniformLineAvg lineLaw
  rw [← sum_subset (subset_univ (lines (F := F) (m := m))) (fun l _ h => by simp [h])]
  have hsum :
      (∑ l : Line F m, avg l.val f) = ∑ l ∈ lines (F := F) (m := m), avg l f := by
    rw [Finset.univ_eq_attach]
    exact sum_attach (lines (F := F) (m := m)) (fun S => avg S f)
  rw [hsum, Finset.sum_div]
  refine sum_congr rfl fun l hl => ?_
  rw [ite_eq_left hl]
  ring

theorem outer_clause_expect (hq : 3 < Fintype.card F) (j : Fin ℓ) (f : (Fin m → F) → ℝ) :
    (𝔼 w : Fin m → F, 𝔼 t ∈ outerParameters C (.inr (j, w)), f (outerPoint C (.inr (j, w)) t)) =
      𝔼 x : Fin m → F, f x := by
  change (𝔼 w : Fin m → F, 𝔼 t ∈ ProjectionPCPCurves.outside C.outerNodes,
    f (outerPoint C (.inr (j, w)) t)) = _
  rw [Finset.expect_comm]
  exact outer_clause_uniform C hq j f

theorem outer_mixed_uniform (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 3 < Fintype.card F)
    (f : (Fin m → F) → ℝ) :
    jobAverage (fun j => 𝔼 t ∈ outerParameters C j, f (outerPoint C j t)) =
      𝔼 x : Fin m → F, f x := by
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  change ((𝔼 l : Line F m, 𝔼 t : F, f (outerPoint C (.inl l) t)) +
    (𝔼 j : Fin ℓ, 𝔼 w : Fin m → F,
      𝔼 t ∈ outerParameters C (.inr (j, w)), f (outerPoint C (.inr (j, w)) t))) / 2 = _
  simp_rw [outer_line_expect C hm f, outer_clause_expect C hq, Fintype.expect_const]
  ring

end Papers.LowTotalDegree.ProjectionPCPFieldOuterLaw
