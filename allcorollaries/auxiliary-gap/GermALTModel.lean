import GermRootCoordinates
import Papers.LowTotalDegree.BCSHalting.ALTFiniteReconstruction

/-! Actual §7 rank model, obtained by applying the exact prior ALT
reconstruction endpoint to the newly verified literal tracial tuple. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.AuxiliaryGap.GermRootCoordinates

open Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits (Index manuscriptGeometry)
open HaltingLCSExtendGerm
open HaltingLCSExtendInput (Coordinates basisDigit)
open HaltingLCSExtendTraceGerm
open HaltingLCSExtendWords.Base (BinaryAlgebra)
open PrecisionCoordinateReconstruction
open ALTTracialTransition (QuotUnits)

noncomputable section

local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)

variable {r : ℕ} {hr : 4 < r}
variable {D E : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, AddCommGroup (D n)]
variable [∀ n, Module (ZMod 2) (D n)] [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]
variable {dim : ℕ → ℕ} {Ω : Ultrafilter ℕ}
variable (A : ApproxRoots (↑Ω : Filter ℕ) dim D E (manuscriptGeometry r hr))

/-- The spectral input comes from the original full-corner approximation
and its nonzero unit; no coordinate model or whole H gap is assumed. -/
theorem actual_germ_rank_model
    (hunit : ∀ᶠ n in (↑Ω : Filter ℕ), A.unit n ≠ 0)
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hDim : ∀ i, 0 < dim i) :
    let need := fun i => Fintype.card (D i)
    ∃ M : ∀ i, ALTRankAlgebraData.Data (d := Fin (dimensions dim need i)),
      RankDataModels (dimensions dim need) Ω (reconstructionTuple dim need (family A)) M := by
  let need := fun i => Fintype.card (D i)
  obtain ⟨κ,hκ,hκ',hGap⟩ := actual_germ_spectral_input_from_nonzero A hunit
  have hDim' (i : ℕ) : 0 < dimensions dim need i := by
    unfold dimensions
    rw [Fintype.card_prod, Fintype.card_fin, growing_auxiliary_dimension]
    exact Nat.mul_pos (hDim i) (by positivity)
  exact ALTFiniteReconstruction.coordinate_reconstruction (dimensions dim need) Ω
    (reconstructionTuple dim need (family A)) κ hκ hκ' hΩ (.of_forall hDim') hGap

end

end HaltingLCS.AuxiliaryGap.GermRootCoordinates
