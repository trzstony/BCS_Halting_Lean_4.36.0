module

public import Papers.LowTotalDegree.BCSHalting.RepeatedAffineData
public import Papers.LowTotalDegree.BCSHalting.ConcreteComparisonVerifier
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.List.GetD

/-! The serializer's flattened column order and the exact repeated
block-diagonal comparison shift. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericRepeatedColumns

open scoped BigOperators

private theorem take_ofFn {A : Type} {m n : ℕ} (h : m ≤ n) (f : Fin n → A) :
    (List.ofFn f).take m = List.ofFn (fun i => f (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [min_eq_left h]
  · intro i h₁ h₂
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl

theorem blockFlatten {A : Type} {n : ℕ} {w : Fin n → ℕ} (f : ∀ i, Fin (w i) → A) :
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

variable {F X Y : Type} [Field F] [Algebra (ZMod 2) F] [Fintype X] [Fintype Y] {r : ℕ}

theorem oneBlock (P : AffineGameReuse.Data X Y 1) (xs : Fin r → X) (ys : Fin r → Y)
    (s : Fin r → F) (j : Fin (RepeatedAffineData.width P xs)) :
    let c := RepeatedAffineData.column P xs j
    ((ConcreteComparisonVerifier.originalLinear (RepeatedAffineData.data P r)
      xs ys).transpose.mulVec
      s) j =
      algebraMap (ZMod 2) F (P.linear (xs c.1) (ys c.1) 0 c.2) * s c.1 := by
  let c := RepeatedAffineData.column P xs j
  change (∑ i : Fin r, algebraMap (ZMod 2) F (RepeatedAffineData.matrixColumn P xs ys i c) * s i) =
    algebraMap (ZMod 2) F (P.linear (xs c.1) (ys c.1) 0 c.2) * s c.1
  rw [Finset.sum_eq_single c.1]
  · simp [RepeatedAffineData.matrixColumn]
  · intro i _ hi
    simp [RepeatedAffineData.matrixColumn, Ne.symm hi]
  · simp

end Papers.LowTotalDegree.BCSHalting.NumericRepeatedColumns
