import NativeKernelNestedViews
import NativeNestedDenseEquiv
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.GetD

/-! Exact ordinal keys in the dependent short table. The prefix sum is
over the actual inner table lengths; equal queries or equal slot names
never cause a collision of occurrence keys. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeKernelShortOrdinals

open HaltingLCS.NativeKernelNestedViews
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open Papers.LowTotalDegree.BCSHalting
open scoped BigOperators

private theorem zipIdx_ofFn {A : Type} {w : ℕ} (f : Fin w → A) :
    (List.ofFn f).zipIdx = List.ofFn (fun i => (f i,i.val)) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_zipIdx,List.getElem_ofFn,Nat.zero_add]

/- The list/prefix lemma below is reused from the pinned
   NumericRepeatedColumns proof, with no repeated-affine imports. -/
private theorem take_ofFn {A : Type} {m n : ℕ} (h : m ≤ n) (f : Fin n → A) :
    (List.ofFn f).take m = List.ofFn (fun i => f (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [min_eq_left h]
  · intro i h₁ h₂
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl

private theorem blockFlatten {A : Type} {n : ℕ} {w : Fin n → ℕ} (f : ∀ i, Fin (w i) → A) :
    (List.ofFn (fun i => List.ofFn (f i))).flatten =
      List.ofFn (fun j : Fin (∑ i, w i) =>
        f (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2) := by
  let L : List (List A) := List.ofFn (fun i => List.ofFn (f i))
  have hL : L.length = n := List.length_ofFn
  have hw : L.map List.length = List.ofFn w := by
    rw [show L = List.ofFn (fun i => List.ofFn (f i)) from rfl, List.map_ofFn]
    change List.ofFn (fun i => (List.ofFn (f i)).length) = _
    simp only [List.length_ofFn]
  have hLen : L.flatten.length = ∑ i, w i := by
    rw [List.length_flatten, hw, List.sum_ofFn]
  change L.flatten = _
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hLen
  · intro j hjL hjR
    let j' : Fin (∑ i, w i) := ⟨j, by simpa only [List.length_ofFn] using hjR⟩
    let c := (finSigmaFinEquiv (n := w)).symm j'
    let pref := ((L.map List.length).take c.1.val).sum
    have hpref : pref = ∑ i : Fin c.1.val, w (Fin.castLE c.1.isLt.le i) := by
      dsimp [pref]
      rw [hw, take_ofFn c.1.isLt.le, List.sum_ofFn]
    have hj : j = pref + c.2.val := by
      have hi : finSigmaFinEquiv c = j' := Equiv.apply_symm_apply _ _
      have hh := congrArg Fin.val hi
      rw [finSigmaFinEquiv_apply, ← hpref] at hh
      exact hh.symm
    have hc : c.1.val < L.length := by rw [hL]; exact c.1.isLt
    have hb : L[c.1.val] = List.ofFn (f c.1) := List.getElem_ofFn ..
    have hlt : c.2.val < (L.flatten.drop pref).length := by
      rw [List.length_drop]
      omega
    have hd : (L.flatten.drop pref).getD c.2.val (f c.1 c.2) = L.flatten.getD j (f c.1 c.2) := by
      simp only [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hjL, List.getElem_drop]
      exact getElem_congr_idx hj.symm
    rw [List.drop_sum_flatten, List.drop_eq_getElem_cons hc, List.flatten_cons, hb,
      List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using c.2.isLt),
      List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using c.2.isLt),
      List.getElem_ofFn, List.getD_eq_getElem _ _ hjL] at hd
    simpa only [List.getElem_ofFn] using hd.symm

variable {r n : ℕ} {l : Fin r → ℕ}
variable (outer : Fin r → CoefficientView) (inner : ∀ i, Fin (l i) → CoefficientView)

def shortAt (t : Σ i, Fin (l i)) : CoefficientView :=
  renumber (flattenView
    (((widths (List.ofFn outer),globalCount n),(t.1.val,0)),(outer t.1,inner t.1 t.2)),
    (finSigmaFinEquiv t).val)

theorem flattened_exact
    (h : ∀ i, NativeKernelViews.table (inputFor (outer i)) = List.ofFn (inner i)) :
    flattened (n,List.ofFn outer) =
      List.ofFn (fun j : Fin (∑ i, l i) =>
        let t := finSigmaFinEquiv.symm j
        flattenView (((widths (List.ofFn outer),globalCount n),(t.1.val,0)),(outer t.1,inner t.1 t.2))) := by
  unfold flattened
  rw [zipIdx_ofFn]
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,group,h]
  exact blockFlatten
    (fun i j => flattenView (((widths (List.ofFn outer),globalCount n),(i.val,0)),(outer i,inner i j)))

theorem short_exact
    (h : ∀ i, NativeKernelViews.table (inputFor (outer i)) = List.ofFn (inner i)) :
    shortTable (n,List.ofFn outer) =
      List.ofFn (fun j : Fin (∑ i, l i) => shortAt (n := n) outer inner (finSigmaFinEquiv.symm j)) := by
  unfold shortTable shortAt
  rw [flattened_exact outer inner h,zipIdx_ofFn,List.map_ofFn]
  simp only [Function.comp_def,Equiv.apply_symm_apply]

theorem key_exact (t : Σ i, Fin (l i)) :
    (shortAt (n := n) outer inner t).2.1 = (finSigmaFinEquiv t).val := rfl

theorem key_injective :
    Function.Injective (fun t => (shortAt (n := n) outer inner t).2.1) :=
  Fin.val_injective.comp finSigmaFinEquiv.injective

theorem exact_weight (t : Σ i, Fin (l i)) :
    NativeRootMassArithmetic.value (shortAt (n := n) outer inner t).2.2.2.2 =
      NativeRootMassArithmetic.value (outer t.1).2.2.2.2 *
      NativeRootMassArithmetic.value (inner t.1 t.2).2.2.2.2 :=
  flattenView_mass
    (((widths (List.ofFn outer),globalCount n),(t.1.val,0)),(outer t.1,inner t.1 t.2))

theorem matrix_unchanged (t : Σ i, Fin (l i)) :
    (shortAt (n := n) outer inner t).2.2.2.1 = (inner t.1 t.2).2.2.2.1 := rfl

theorem slots_length (t : Σ i, Fin (l i)) :
    (shortAt (n := n) outer inner t).2.2.1.length = (inner t.1 t.2).2.2.1.length := by
  simp only [shortAt,renumber,flattenView,List.length_map]

end HaltingLCS.NativeKernelShortOrdinals

#print axioms HaltingLCS.NativeKernelShortOrdinals.short_exact
#print axioms HaltingLCS.NativeKernelShortOrdinals.key_injective
#print axioms HaltingLCS.NativeKernelShortOrdinals.exact_weight
#print axioms HaltingLCS.NativeKernelShortOrdinals.matrix_unchanged
#print axioms HaltingLCS.NativeKernelShortOrdinals.slots_length
