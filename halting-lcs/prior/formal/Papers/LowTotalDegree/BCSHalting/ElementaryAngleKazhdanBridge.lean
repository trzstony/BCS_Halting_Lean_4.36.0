module

public import Papers.LowTotalDegree.BCSHalting.ElementaryCoordinateProjectionAngle
public import Papers.LowTotalDegree.BCSHalting.ElementaryDiagonalBlock
import Mathlib.Tactic

/-! The external quantitative input to the coordinate projection angle
is a Kazhdan bound for the genuine smaller elementary matrix group on
the complementary index type. No subgroup embedding is postulated. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryAngleKazhdanBridge

open CorrectedCodeMatrixAction ElementaryBlockColumns ElementaryDiagonalBlock
open HilbertSubgroupProjection ElementaryCoordinateAngle

variable {I A H : Type} [Fintype I] [DecidableEq I] [Ring A]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (D : Set I) [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)]
variable (U : elementary I A →* H ≃ₗᵢ[ℝ] H)

/-- Local Kazhdan bound in the genuine `EL_m(A)` action pulled back
along the concrete block inclusion, in elementary-root form. -/
def ComplementaryKazhdan (c : ℝ) : Prop :=
  let action := U.comp (elementaryInclusion D)
  ∀ x ∈ (fixed action ⊤)ᗮ, ∃ (i j : (Dᶜ : Set I)) (hij : i ≠ j) (a : A),
    c / Real.sqrt (Fintype.card (Dᶜ : Set I)) * ‖x‖ ≤ ‖action (root i j hij a) x - x‖

theorem local_Kazhdan_supplies_movement {c : ℝ} (h : ComplementaryKazhdan D U c) :
    KazhdanMovement U D c := by
  intro x hx
  have he :
      fixed (U.comp (elementaryInclusion D)) ⊤ = fixed U (diagonal D) := by
    rw [fixed_comp_top, elementaryInclusion_range]
  have hx' : x ∈ (fixed (U.comp (elementaryInclusion D)) ⊤)ᗮ := by
    rw [he]
    exact hx
  obtain ⟨i, j, hij, a, hMove⟩ := h x hx'
  refine ⟨⟨i, j, hij, a⟩, ?_⟩
  have hr : elementaryInclusion D (root i j hij a) =
      root i.val j.val (fun h => hij (Subtype.ext h)) a :=
    Subtype.ext (unitInclusion_root D i j hij a)
  change _ ≤ ‖U (elementaryInclusion D (root i j hij a)) x - x‖ at hMove
  rw [hr] at hMove
  exact hMove

end Papers.LowTotalDegree.BCSHalting.ElementaryAngleKazhdanBridge
