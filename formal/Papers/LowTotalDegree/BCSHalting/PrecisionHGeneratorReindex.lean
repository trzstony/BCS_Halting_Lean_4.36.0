module
public import Papers.LowTotalDegree.BCSHalting.PrecisionHSelected
public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceGaps
import Mathlib.Tactic

/-! The indexed H generator list used by the compiler is a permutation
of the literal H alphabet used in the completed Kazhdan estimate. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHGeneratorReindex

open Matrix Filter MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionHSelected PrecisionFiniteCompiler PrecisionHLocal
open ALTTracialTransition ALTTracialEnergy ALTActualGapSmoothing
open HilbertFixedProjection TracialHilbertAction
open scoped BigOperators Matrix.Norms.Frobenius

def equiv (n : ℕ) : HGen n ≃ HLetter (n + 1) := by
  classical
  let L := Encodable.sortedUniv (HLetter (n + 1))
  have hh : (hGenerators (n + 1)).length = L.length := by simp [hGenerators, L]
  let e : HGen n ≃ Fin L.length :=
    { toFun := Fin.cast hh
      invFun := Fin.cast hh.symm
      left_inv := fun j => Fin.ext rfl
      right_inv := fun j => Fin.ext rfl }
  exact e.trans ((Encodable.sortedUniv_nodup _).getEquivOfForallMemList L Encodable.mem_sortedUniv)

instance nonemptyGen (n : ℕ) : Nonempty (HGen n) :=
  ⟨(equiv n).symm (.inr (.inr 0))⟩

theorem generator_get (n : ℕ) (j : HGen n) :
    (hGenerators (n + 1)).get j = [(equiv n j, false)] := by
  unfold hGenerators equiv
  simp only [Equiv.trans_apply, List.Nodup.getEquivOfForallMemList_apply]
  let L := Encodable.sortedUniv (HLetter (n + 1))
  have hj : j.val < L.length := by simpa only [hGenerators, List.length_map, L] using j.isLt
  change (L.map (fun s => [(s, false)])).get ⟨j.val, j.isLt⟩ = [(L[j.val]'hj, false)]
  rw [List.get_eq_getElem, List.getElem_map]

theorem measured_eq {n : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (U : Letter (n + 1) → unitary (Matrix m m ℂ)) (j : HGen n) :
    measuredH U j = U (hLabel (n + 1) (equiv n j)) := by
  unfold measuredH
  rw [generator_get]
  simp [MatrixRationalSOSSearch.relabel]

theorem fixed_reindex {I J : Type} (e : I ≃ J) (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
    (U : J → Units dim) :
    fixedSubspace (isoFamily dim Ω (U ∘ e)) = fixedSubspace (isoFamily dim Ω U) := by
  ext x
  rw [mem_fixedSubspace_iff, mem_fixedSubspace_iff]
  constructor
  · intro hx j
    cases j with
    | inl j =>
      simpa only [isoFamily, Function.comp_apply, Sum.elim_inl, Equiv.apply_symm_apply]
        using hx (.inl (e.symm j))
    | inr j =>
      simpa only [isoFamily, Function.comp_apply, Sum.elim_inr, Equiv.apply_symm_apply]
        using hx (.inr (e.symm j))
  · intro hx j
    cases j with
    | inl j => exact hx (.inl (e j))
    | inr j => exact hx (.inr (e j))

theorem energy_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ) (U : J → Units dim) (x : L2 dim Ω) :
    completedEnergy dim Ω (U ∘ e) x = completedEnergy dim Ω U x := by
  unfold completedEnergy
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end Papers.LowTotalDegree.BCSHalting.PrecisionHGeneratorReindex
