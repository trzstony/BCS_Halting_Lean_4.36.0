import Papers.LowTotalDegree.BCSHalting.ComparisonRowSampling
import Mathlib.Tactic

/-! Matrix-valued transport of the old exact row and incidence laws. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesTraceSupport

theorem sum_supported {I J R : Type} [Fintype I] [Fintype J] [AddCommMonoid R]
    (e : I ↪ J) (w : J → R) (hz : ∀ j, j ∉ Set.range e → w j = 0) :
    (∑ j, w j) = ∑ i, w (e i) := by
  classical
  calc
    (∑ j, w j) = ∑ j ∈ Finset.univ.map e, w j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply hz j
      simpa using hj
    _ = _ := by simp

open Papers.LowTotalDegree.BCSHalting.ComparisonRowSampling
open Classical

theorem sum_weight_smul {F X Y R : Type} [Field F] [Fintype F] [Fintype X] [Fintype Y]
    [AddCommMonoid R] [Module ℝ R] {b k : ℕ}
    (p : X → Y → ℝ) (f : Fin 3 × Row X Y F b k → R) :
    ∑ a, weight p a • f a =
      (1 / 3 : ℝ) • ∑ i : Fin 3, ∑ x, ∑ y, p x y •
        ((Fintype.card (Fin k → F) : ℝ)⁻¹ • ∑ s,
          ((Fintype.card (Fin b → F) : ℝ)⁻¹ • ∑ h, f (i, (x, y), h, s))) := by
  simp only [weight,Fintype.sum_prod_type,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro h _
  simp only [smul_smul]
  congr 1
  ring

end HaltingLCS.NativeRevisionConsequencesTraceSupport
#print axioms HaltingLCS.NativeRevisionConsequencesTraceSupport.sum_supported
#print axioms HaltingLCS.NativeRevisionConsequencesTraceSupport.sum_weight_smul
