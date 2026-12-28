import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedAtoms
import NativeQuadraticAnalyticSelectedActualAmplifiedLocalControls
import NativeQuadraticAnalyticSelectedActualSelectedWithPermutation
import NativeQuadraticAnalyticSelectedActualSelectedBlockCenter

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap ALTModelCenterAtoms HaltingLCS.ActualSelectedBlock
open CenterSignRounding CenterPartitionSupport CenterMarkovBoundary WeightedCutHilbert

noncomputable section
variable (T : ℕ → Spec) (dim : ℕ → ℕ)
variable (M : ∀ i, ALTRankAlgebraData.Data (d := Fin (AmpDim T dim i)))

theorem actual_rank_atom_sum_mem (i : ℕ) (f : (M i).J → ℝ) :
    @form (M i).J (Fin (AmpDim T dim i)) (M i).fintype (M i).decEq inferInstance inferInstance
      (concreteAmplifiedAtoms T dim M i) f ∈ (M i).algebra := by
  let _ : Fintype (M i).J := (M i).fintype
  let _ : DecidableEq (M i).J := (M i).decEq
  unfold form
  apply Subalgebra.sum_mem
  intro j _
  have he := atom_mem_rankAlgebra (AmpDim T dim) M i j
  exact Subalgebra.smul_mem (M i).algebra he (f j : ℂ)

theorem actual_rank_cut_mem (i : ℕ) (f : (M i).J → Bool) :
    let _ : Fintype (M i).J := (M i).fintype
    let _ : DecidableEq (M i).J := (M i).decEq
    cutProj (concreteAmplifiedAtoms T dim M i) f ∈ (M i).algebra := by
  let _ : Fintype (M i).J := (M i).fintype
  let _ : DecidableEq (M i).J := (M i).decEq
  exact actual_rank_atom_sum_mem T dim M i (indicator f)

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_rank_cut_mem
