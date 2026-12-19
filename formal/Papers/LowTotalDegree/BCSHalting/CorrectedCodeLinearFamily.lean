module

public import Papers.LowTotalDegree.BCSHalting.CorrectedCodeRootAction
public import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic

/-! Exact binary-linear extension of the corrected coordinate code
and equivariance for each binary elementary matrix generator. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CorrectedCodeLinearFamily

open Finset CorrectedCodeRootAction
open scoped BigOperators

variable {I A M : Type*} [Fintype I] [Ring A] [AddCommGroup M] [Module (ZMod 2) M]

/-- The exact extension (v mapsto \sum_i v_i u_i) to binary columns. -/
def extend (u : I → M) : (I → ZMod 2) →ₗ[ZMod 2] M where
  toFun v := ∑ i, v i • u i
  map_add' v w := by
    change (∑ i, (v i + w i) • u i) = (∑ i, v i • u i) + ∑ i, w i • u i
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' z v := by
    change (∑ i, (z * v i) • u i) = z • ∑ i, v i • u i
    rw [Finset.smul_sum]
    simp only [mul_smul]

theorem extend_def (u : I → M) (v : I → ZMod 2) :
    extend u v = ∑ i, v i • u i := rfl

omit [Ring A] in
theorem extend_split [DecidableEq I] (u : I → M) (v : I → ZMod 2) (i : I) :
    extend u v = (∑ k ∈ univ.erase i, v k • u k) + v i • u i :=
  (Finset.sum_erase_add univ _ (Finset.mem_univ i)).symm

/-- An elementary addition of a scalar to a coordinate adds that scalar
times the coordinate sign to the extended sign. -/
theorem extend_update [DecidableEq I] (u : I → M) (v : I → ZMod 2)
    (i : I) (z : ZMod 2) :
    extend u (Function.update v i (v i + z)) = extend u v + z • u i := by
  have heq : (∑ k ∈ univ.erase i, Function.update v i (v i + z) k • u k) =
      ∑ k ∈ univ.erase i, v k • u k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [extend_split u (Function.update v i (v i + z)) i, heq, Function.update_self,
    extend_split u v i, add_smul, add_assoc]

/-- Binary elementary roots act equivariantly on the linear extension.
This applies in particular to the translated codewords. -/
theorem equivariant_unit [DecidableEq I] (R : Roots I A M) (u : I → M)
    (hu : Good R u) (v : I → ZMod 2) (i j : I) (hij : i ≠ j) :
    R.act i j 1 (extend u v) = extend u (Function.update v i (v i + v j)) := by
  have heq : (∑ k ∈ univ.erase j, R.act i j 1 (v k • u k)) =
      ∑ k ∈ univ.erase j, v k • u k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_smul, hu.fixed i j k hij (Finset.mem_erase.mp hk).1]
  rw [extend_split u v j, map_add, map_sum, heq, map_smul, hu.unit i j hij,
    smul_add, extend_update, extend_split u v j, add_assoc]

end Papers.LowTotalDegree.BCSHalting.CorrectedCodeLinearFamily
