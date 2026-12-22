import PairIdentification
import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitRational
import Papers.LowTotalDegree.BCSHalting.CVYBaseGeometry

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting HaltingLCSExtendSplits HaltingLCSRootWords HaltingGroupWitness
open HaltingLCS.DetectingSupport
open CVYBase (Binary)
open CVY.Weighted

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
variable (mark : Finset (Fin T.length)) (q : Root r hr)

def registryIndex : Fin (Fintype.card (Label T r hr mark q)) ≃ Label T r hr mark q :=
  (Fintype.equivFin _).symm

local instance finiteGenerators : Finite (TilingGenerator T.length) :=
  Finite.of_injective (FourRelatorCompiler.index T) (FourRelatorCompiler.index_injective T)

def registryVector : Fin (Fintype.card (Label T r hr mark q)) →
    Binary (Module.finrank (ZMod 2) (V2 T)) :=
  fun j => (Module.finBasis (ZMod 2) (V2 T)).equivFun
    (coefficientLabel T r hr mark q (registryIndex T r hr mark q j))

theorem registryVector_injective : Function.Injective (registryVector T r hr mark q) :=
  (Module.finBasis (ZMod 2) (V2 T)).equivFun.injective.comp
    ((coefficientLabel_injective T r hr mark q).comp (registryIndex T r hr mark q).injective)

def registryWeight (j : Fin (Fintype.card (Label T r hr mark q))) : ℚ≥0 :=
  ⟨actualLabelLaw T r hr mark q (registryIndex T r hr mark q j),
    (actualLabelLaw_pos T r hr mark q _).le⟩

theorem registryWeight_total : ∑ j, registryWeight T r hr mark q j = 1 := by
  apply NNRat.coe_injective
  rw [NNRat.cast_sum, NNRat.cast_one]
  change ∑ j, actualLabelLaw T r hr mark q (registryIndex T r hr mark q j) = 1
  rw [Equiv.sum_comp]
  exact actualLabelLaw_normalized T r hr mark q

def registryPMF : PMF (Fin (Fintype.card (Label T r hr mark q))) :=
  rationalLaw (registryWeight T r hr mark q) (registryWeight_total T r hr mark q)

theorem registryPMF_rational : HasRationalMass (registryPMF T r hr mark q) :=
  hasRationalMass_rationalLaw _ _

theorem registryPMF_mass (j : Fin (Fintype.card (Label T r hr mark q))) :
    registryPMF T r hr mark q j = ENNReal.ofReal
      ((actualLabelLaw T r hr mark q (registryIndex T r hr mark q j) : ℚ) : ℝ) := by
  rw [registryPMF, rationalLaw, PMF.ofFintype_apply]
  rfl

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.registryWeight_total
#print axioms HaltingLCS.LiteralTests.registryPMF_rational
#print axioms HaltingLCS.LiteralTests.registryPMF_mass
