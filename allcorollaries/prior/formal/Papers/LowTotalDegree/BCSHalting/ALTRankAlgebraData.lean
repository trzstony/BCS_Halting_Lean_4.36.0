module
public import Papers.LowTotalDegree.BCSHalting.ALTAssemblyRankLoss
public import Papers.LowTotalDegree.BCSHalting.ALTClassTransportFormula
import Mathlib.Tactic

/-! The reconstructed class factors and the complementary full factor
give the exact numerical rank-model interface used downstream. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTRankAlgebraData

open Matrix Round ALTClassFrames ALTClassAlgebra ALTAssemblyRankLoss ALTFullFrameTransport
open ALTCornerGapFrame ALTClassTransportFormula CenterRankClassAlgebra CenterBlockTwirl
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
local notation "M" => Matrix d d ℂ
variable (n r : C → ℕ)

structure Data where
  J : Type
  fintype : Fintype J
  decEq : DecidableEq J
  size : J → ℕ
  mult : J → ℕ
  size_pos : ∀ j, NeZero (size j)
  mult_pos : ∀ j, NeZero (mult j)
  transport : Matrix (Σ j, Fin (size j) × Fin (mult j))
    (Σ j, Fin (size j) × Fin (mult j)) ℂ ≃⋆ₐ[ℂ] M

def Data.algebra (D : Data (d := d)) : Subalgebra ℂ M :=
  @rankAlgebra D.J d D.fintype D.decEq _ _ D.size D.mult D.transport

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
set_option maxHeartbeats 850000 in
-- Use the supplied finite coordinate instances to construct the rank data.
-- Register the positive ranks in the optional complementary factor.
theorem exists_data [∀ c, NeZero (n c)] [∀ c, NeZero (r c)]
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V) :
    Nonempty (Data (d := d)) := by
  let W := frame n r V
  have hW : Wᴴ * W = 1 := frame_gram n r V hg
  let R := 1 - W * Wᴴ
  by_cases hR : R = 0
  · have hc : W * Wᴴ = 1 := (sub_eq_zero.mp hR).symm
    exact ⟨⟨C, inferInstance, inferInstance, n, r, inferInstance, inferInstance,
      changeFrame W hW hc⟩⟩
  · have hP : IsProj R := frame_proj n r W hW
    have hRank : NeZero R.rank := rank_nonzero_of_proj_ne_zero R hP hR
    obtain ⟨J, hJ, hJc⟩ := exists_rank_frame R hP
    have hn (i : Option C) : NeZero (nFull n R.rank i) := by
      cases i
      · exact hRank
      · infer_instance
    have hr (i : Option C) : NeZero (rFull r i) := by
      cases i <;> infer_instance
    exact ⟨⟨Option C, inferInstance, inferInstance, nFull n R.rank, rFull r, hn, hr,
      transport n r W J hW hJ hJc⟩⟩

end Papers.LowTotalDegree.BCSHalting.ALTRankAlgebraData
