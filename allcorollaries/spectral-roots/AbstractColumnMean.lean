import AbstractRectangleColumns
import SixRectangleProjectedMean

/-! The projected mean on an abstract Steinberg-root image needs only
the actual columnwise fixedness of the tuple vectors. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open Papers.LowTotalDegree.BCSHalting
open HilbertSubgroupProjection FixedSpanAngleAveraging
open scoped BigOperators

variable {X K A G : Type} {H : Type*} [Fintype X] [Fintype K]
variable [Fintype (K ↪ X)] [Nonempty (K ↪ X)]
variable [Ring A] [CharP A 2] [Group G] [RootSystem X A G]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exact 16k/√m majority-projection estimate on the actual
column subgroups, with no matrix factorization and no premise about
decomposing a rectangle. -/
theorem projected_mean_from_actual_columns (color : X → Fin 3)
    (hSurj : Function.Surjective color) (U : G →* H ≃ₗᵢ[ℝ] H)
    (v : (K ↪ X) → H) (hNorm : ∀ f, ‖v f‖ ≤ 1)
    (Q : H →L[ℝ] H) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (hQComm : ∀ g x, U g (Q x) = Q (U g x))
    (hOrtho : Q (tupleAverage v) ∈ (fixed U ⊤)ᗮ)
    (hm : 0 < (Fintype.card X : ℝ))
    (hFix : ∀ i f, (∀ a, f a ≠ i) → v f ∈ fixed U (allColumn (A := A) (G := G) i)) :
    ‖Q (tupleAverage v)‖ ≤ 16 * (Fintype.card K : ℝ) / Real.sqrt (Fintype.card X) := by
  classical
  apply projected_mean_le_six_rectangle (A := A) color hSurj U v hNorm Q hQ hQComm hOrtho hm
  intro b c hbc g hg
  obtain ⟨col,hc,hi,heq,hMem⟩ := block_as_columns color hbc g hg
  exact ⟨col,hc,hi,heq,fun i f hf => hFix i f hf (col i) (hMem i)⟩

end HaltingLCS.SpectralRoots
