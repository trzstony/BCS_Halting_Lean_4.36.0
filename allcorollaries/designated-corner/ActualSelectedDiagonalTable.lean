import ActualSelectedDiagonalCore
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 60000

namespace HaltingLCS.ActualSelectedBlock
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualCornerErrors
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSExtendGerm HaltingLCSExtendCornerGerm

noncomputable section

theorem all_varying_sections_lift
    {K G : Type} [Finite K] {D : ℕ → Type}
    (Ω : Ultrafilter ℕ) (dim : ℕ → ℕ)
    (W : ∀ i, (K × D i) → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
    (φ : G → TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) dim)
    (hAlias : ∀ (k : K) (a : ∀ i, D i), ∃ g : G, φ g = fixedKind Ω dim W k a)
    (u : ∀ i, K × D i) :
    ∃ g : G, φ g = TracialUnitaryQuotient.q (Ω : Filter ℕ) dim (fun i => W i (u i)) := by
  obtain ⟨p,hp⟩ := varyingKind_eq_fixed Ω dim W u
  obtain ⟨g,hg⟩ := hAlias p (fun i => (u i).2)
  exact ⟨g,hg.trans hp.symm⟩

variable {D E : ℕ → Type} [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]
variable [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod 2) (E i)]
variable {r : ℕ} {hr : 4 < r} {S : Type}
variable (Ω : Ultrafilter ℕ) (dim : ℕ → ℕ)
variable (R : CornerRoots (Ω : Filter ℕ) dim D E (manuscriptGeometry r hr))
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) D)
variable (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) D R.unit)

local notation "P" => diagonalSubgroup r hr (R.extensionInput coords hunit)
local notation "qq" => TracialUnitaryQuotient.q (Ω : Filter ℕ) dim

/-- The hTable premise of both complex and full L² selected-center
ergodicity. The alias may hold only in the quotient, so differing
finite polar choices are permitted. -/
theorem actual_diagonal_sections_table
    (W : ∀ i, (GermFirstBlock.FirstPairs r × D i) → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
    (hAlias : ∀ (p : GermFirstBlock.FirstPairs r) (a : ∀ i, D i), fixedKind Ω dim W p a =
      qq (fun i => R.T i p.val.1.val p.val.2.val (R.includeD i (a i))))
    (u : ∀ i, GermFirstBlock.FirstPairs r × D i) :
    ∃ g : P, (P).subtype g = qq (fun i => W i (u i)) := by
  refine all_varying_sections_lift Ω dim W (P).subtype (fun p a => ?_) u
  refine ⟨diagonalSection Ω dim R coords hunit p a,?_⟩
  exact (diagonalSection_lookup Ω dim R coords hunit p a).trans (hAlias p a).symm

end
end HaltingLCS.ActualSelectedBlock

#print axioms HaltingLCS.ActualSelectedBlock.all_varying_sections_lift
#print axioms HaltingLCS.ActualSelectedBlock.actual_diagonal_sections_table
