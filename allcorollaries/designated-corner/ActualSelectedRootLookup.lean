import ActualSelectedParabolicGroup
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendCornerGerm

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! Coordinate lookup of original degree-one P and H roots in the
already compressed group, and the exact common pool of coefficients. -/
namespace HaltingLCS.ActualSelectedBlock

open Filter Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap
open HaltingLCSExtendInput HaltingLCSExtendSplits HaltingLCSExtendGerm
open HaltingLCSExtendWords.Base HaltingLCSExtendCornerGerm
open HaltingLCSExtendTraceGerm.ApproxRoots (coeff coeff_generates)
open ParabolicFromExtension (color)

noncomputable section

variable {D E : ℕ → Type} [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]
variable [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod 2) (E i)] {S : Type}
variable (Ω : Ultrafilter ℕ) {r : ℕ} {hr : 4 < r} (dim : ℕ → ℕ)
variable (R : CornerRoots (Ω : Filter ℕ) dim D E (manuscriptGeometry r hr))
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) D)
variable (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) D R.unit)

def originalCoeffSection (a : ∀ i, D i) : BinaryAlgebra S :=
  coeff coords (cls (Ω : Filter ℕ) D a)

theorem originalCoeffSection_range :
    Set.range (originalCoeffSection Ω coords) = Set.range (coeff coords) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨cls (Ω : Filter ℕ) D a,rfl⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := cls_surjective (Ω : Filter ℕ) D b
    exact ⟨a,rfl⟩

include hunit in
theorem originalCoeffSection_one : 1 ∈ Set.range (originalCoeffSection Ω coords) := by
  refine ⟨R.unit,?_⟩
  change first (coords.symm (cls (Ω : Filter ℕ) D R.unit)) = _
  rw [← hunit, LinearEquiv.symm_apply_apply, first_unit]

theorem originalCoeffSection_generates :
    Algebra.adjoin (ZMod 2) (Set.range (originalCoeffSection Ω coords)) = ⊤ := by
  rw [originalCoeffSection_range, coeff_generates]

/-- Identification with the exact corner sequence requires no
amplification followed by another choice of selected corner. -/
theorem ordered_root_original_section {i j : Index r} (hij : i ≠ j)
    (hle : color i ≤ color j) (a : ∀ n, D n) :
    ParabolicFromExtension.root (R.extensionInput coords hunit) i j hij
      (originalCoeffSection Ω coords a) =
      TracialUnitaryQuotient.q (Ω : Filter ℕ) dim (fun n => R.T n i j (R.includeD n (a n))) := by
  rw [ParabolicFromExtension.root_eq_poly (R.extensionInput coords hunit) hij hle]
  exact R.extend_cls coords hunit (ParabolicFromExtension.allowed hij hle) a

end
end HaltingLCS.ActualSelectedBlock

#print axioms HaltingLCS.ActualSelectedBlock.originalCoeffSection_one
#print axioms HaltingLCS.ActualSelectedBlock.originalCoeffSection_generates
#print axioms HaltingLCS.ActualSelectedBlock.ordered_root_original_section
