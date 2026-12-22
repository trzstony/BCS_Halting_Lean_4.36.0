import SteinbergPresentation
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTraceGerm

set_option autoImplicit false

namespace HaltingLCS.SteinbergExtension

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSExtendWords.Base
open HaltingLCS.SpectralRoots.SteinbergPresentation
open scoped commutatorElement

noncomputable section

variable {I J E S G : Type} [AddCommGroup E] [Module (ZMod 2) E] [Group G]
  {K : Geometry I} (P : Input K S E G) (F : J ↪ I)
  (hF : ∀ i j, K.block (F i) = K.block (F j))

include hF in
theorem allowed {i j : J} (hij : i ≠ j) : K.Allowed (F i) (F j) :=
  ⟨F.injective.ne hij, (hF i j).le⟩

def imageLetter (x : Letter J (BinaryAlgebra S)) : G :=
  (P.toBase.poly (allowed F hF x.off) x.coeff).toMul

/-- Pull back the group action on any single diagonal block using the
actual Steinberg presentation, without an elementary-matrix quotient
or an assumption on its kernel. -/
def steinbergHom : Steinberg J (BinaryAlgebra S) →* G :=
  PresentedGroup.toGroup (f := imageLetter P F hF) (by
    intro w h
    change Relation w at h
    cases h with
    | add i j h a b =>
      simp only [letter, map_mul, map_inv, FreeGroup.lift_apply_of, imageLetter, map_add]
      exact mul_inv_cancel _
    | separated i j k l hij hkl hjk hli a b =>
      simp only [EJClassTwoAngle.commutator, letter, map_mul, map_inv, FreeGroup.lift_apply_of]
      change ⁅imageLetter P F hF ⟨i,j,hij,a⟩, imageLetter P F hF ⟨k,l,hkl,b⟩⁆ = 1
      apply commutatorElement_eq_one_iff_commute.mpr
      exact P.toBase.poly_commute (allowed F hF hij) (allowed F hF hkl)
        ⟨F.injective.ne hli.symm, F.injective.ne hjk⟩ a b
    | chain i j k hij hjk hik a b =>
      simp only [EJClassTwoAngle.commutator, letter, map_mul, map_inv, FreeGroup.lift_apply_of]
      change ⁅imageLetter P F hF ⟨i,j,hij,a⟩, imageLetter P F hF ⟨j,k,hjk,b⟩⁆ *
        (imageLetter P F hF ⟨i,k,hik,a*b⟩)⁻¹ = 1
      rw [show ⁅imageLetter P F hF ⟨i,j,hij,a⟩, imageLetter P F hF ⟨j,k,hjk,b⟩⁆ =
        imageLetter P F hF ⟨i,k,hik,a*b⟩ from
          P.toBase.poly_product (allowed F hF hij) (allowed F hF hjk) (F.injective.ne hik) a b,
        mul_inv_cancel])

@[simp] theorem steinbergHom_gen {i j : J} (hij : i ≠ j) (a : BinaryAlgebra S) :
    steinbergHom P F hF (gen i j hij a) = (P.toBase.poly (allowed F hF hij) a).toMul := by
  rw [steinbergHom, gen, PresentedGroup.toGroup.of]
  rfl

end

end HaltingLCS.SteinbergExtension
