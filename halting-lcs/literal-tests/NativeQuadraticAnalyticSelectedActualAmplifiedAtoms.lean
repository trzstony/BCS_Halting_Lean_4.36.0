import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedWalk

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap CenterSignRounding

noncomputable section

abbrev AmpDim (T : ℕ → Spec) (dim : ℕ → ℕ) :=
  dimensions dim (actualAmplificationNeed T)

def concreteAmplifiedAtoms (T : ℕ → Spec) (dim : ℕ → ℕ)
    (model : ∀ i, ALTRankAlgebraData.Data (d := Fin (AmpDim T dim i))) :
    ∀ i, @Atoms (model i).J (Fin (AmpDim T dim i)) (model i).fintype (model i).decEq (inferInstance) (inferInstance) :=
  ALTModelCenterAtoms.rankAtoms (AmpDim T dim) model

theorem concreteAmplifiedAtoms_ne (T : ℕ → Spec) (dim : ℕ → ℕ)
    (model : ∀ i, ALTRankAlgebraData.Data (d := Fin (AmpDim T dim i))) :
    ∀ i (j : (model i).J), @Atoms.p (model i).J (Fin (AmpDim T dim i)) (model i).fintype (model i).decEq (inferInstance) (inferInstance)
      (concreteAmplifiedAtoms T dim model i) j ≠ 0 :=
  ALTModelCenterAtoms.atom_ne_zero (AmpDim T dim) model

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.concreteAmplifiedAtoms
#print axioms HaltingLCS.QuadraticSelected.concreteAmplifiedAtoms_ne
