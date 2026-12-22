import ActualSelectedParabolicSigns

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

/-! Identify the Section 8 spare column with the already selected sign
subgroup on the transport of the ambient labeled atoms. -/
namespace HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap.Parabolic
open Filter TracialMatrixQuotient TracialQuotientAction TracialCenterSignModule
open LocalCenterNormalizer CornerBasisTransfer CenterMaskedRankModel
open CenterMaskedInternalRankModel CenterRankClassInternal
open HaltingLCSExtendInput HaltingLCSExtendSplits HaltingLCSExtendWords.Base

noncomputable section

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (d : ℕ → ℕ) (n m : ∀ i, J i → ℕ) (s : ∀ i, J i → Bool)
variable (T : ∀ i, Model (n i) (m i) ≃⋆ₐ[ℂ] M d i)
variable (B : ∀ i, CornerCoordinates (cutAmbient (n i) (m i) (s i) (T i)))
variable (Ω : Ultrafilter ℕ)
local notation "dd" => CenterMaskedInternalRankModel.dim d n m s T B
local notation "GG" => TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) dd
local notation "L" => fun i => nLive (n i) (s i)
local notation "R" => fun i => rLive (m i) (s i)
local notation "W" => rankTransport d n m s T B

variable [∀ i j, NeZero (n i j)]

set_option synthInstance.maxHeartbeats 240000 in
theorem selected_center_involution_is_old_sign
    (C : Subring (RingQuotient (fun i => rank (B i)) (Ω : Filter ℕ)))
    (hInt : HasInternalRankModel dd L R W (Ω : Filter ℕ) C)
    (g : GG) (hg : g * g = 1) (hcent : (embedUnits dd (Ω : Filter ℕ) g).val ∈ centerIn C) :
    g ∈ signSubgroup dd (Ω : Filter ℕ) (oldAtoms d n m s T B) := by
  let (i : ℕ) (j : Marked (s i)) : NeZero (nLive (n i) (s i) j) :=
    inferInstanceAs (NeZero (n i j.val))
  rw [← same_sign_subgroup d n m s T B (Ω : Filter ℕ)]
  exact selected_center_involution_is_sign dd Ω L R W C hInt g hg hcent

end
end HaltingLCS.ActualSelectedBlock

#print axioms HaltingLCS.ActualSelectedBlock.selected_center_involution_is_old_sign
