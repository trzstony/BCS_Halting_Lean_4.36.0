module
public import Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalCenterWalk
public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceGaps
import Mathlib.Tactic

/-! The verifier's indexed word list and the literal P alphabet
give the same normalized lazy center walk. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionGeneratorWalkReindex
open Matrix Finset MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionCanonicalCenterWalk PrecisionTransvectionLists PrecisionWorstWords
open CenterMarkovWalk CenterMarkovNormalized CenterSignRounding
open scoped BigOperators Matrix.Norms.Frobenius

def genEquiv (n : ℕ) : GenIndex n ≃ PLetter (n + 1) := by
  classical
  let L := Encodable.sortedUniv (PLetter (n + 1))
  have hh : (generators (n + 1)).length = L.length := by simp [generators, L]
  let e : GenIndex n ≃ Fin L.length :=
    { toFun := Fin.cast hh
      invFun := Fin.cast hh.symm
      left_inv := fun j => Fin.ext rfl
      right_inv := fun j => Fin.ext rfl }
  exact e.trans ((Encodable.sortedUniv_nodup _).getEquivOfForallMemList L Encodable.mem_sortedUniv)

theorem generator_get (n : ℕ) (j : GenIndex n) :
    (generators (n + 1)).get j = [(genEquiv n j, false)] := by
  unfold generators genEquiv
  simp only [Equiv.trans_apply, List.Nodup.getEquivOfForallMemList_apply]
  let L := Encodable.sortedUniv (PLetter (n + 1))
  have hj : j.val < L.length := by simpa only [generators, List.length_map, L] using j.isLt
  change (L.map (fun s => [(s, false)])).get ⟨j.val, j.isLt⟩ = [(L[j.val]'hj, false)]
  rw [List.get_eq_getElem, List.getElem_map]

theorem generatorMeasured_eq {n : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (U : Letter (n + 1) → unitary (Matrix m m ℂ)) (j : GenIndex n) :
    generatorMeasured U j = U (pLabel (n + 1) (genEquiv n j)) := by
  unfold generatorMeasured
  rw [generator_get]
  simp [PrecisionTripleBudget.measured, MatrixRationalSOSSearch.relabel]

theorem walk_reindex {n : ℕ} {m J : Type} [Fintype m] [DecidableEq m] [Fintype J] [DecidableEq J]
    (A : Atoms J m) (U : Letter (n + 1) → unitary (Matrix m m ℂ)) :
    w A (generatorMeasured U) = w A (fun p => U (pLabel (n + 1) p)) := by
  have h (x y : J) :
      reversibleWeight A (generatorMeasured U) x y =
        reversibleWeight A (fun p => U (pLabel (n + 1) p)) x y := by
    unfold reversibleWeight
    apply Fintype.expect_equiv (genEquiv n)
    intro j
    rw [generatorMeasured_eq]
  have h' := funext fun x => funext fun y => h x y
  unfold w
  rw [h']

end Papers.LowTotalDegree.BCSHalting.PrecisionGeneratorWalkReindex
