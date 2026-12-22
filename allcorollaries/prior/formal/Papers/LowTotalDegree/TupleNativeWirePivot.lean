module

public import Papers.LowTotalDegree.TupleNativeWireHorner
import Mathlib.Tactic

/-! Scan the original direction for its first nonzero coefficient row and
produce the same hidden line parameter from the first pivot. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM Finset

abbrev NativePivotInput := ℕ × List (List Bool)

def nativePivotEncoding : NativePivotInput ↪ List Bool := encPair encUnary (encList encBits)

def nativeFirstPivot (p : NativePivotInput) : Option ℕ :=
  (List.range p.2.length).find? (fun i =>
    !(p.2.getD i [] == List.replicate p.1 false))

theorem nativeFirstPivot_polytime :
    ComputableInPolyTime nativeFirstPivot nativePivotEncoding (encOption encUnary) := by
  unfold nativeFirstPivot
  apply ComputableInPolyTime.findWithInput
  · unfold nativePivotEncoding
    fun_prop
  · have hlist : ComputableInPolyTime (fun p : NativePivotInput × ℕ => p.1.2)
        (encPair nativePivotEncoding encUnary) (encList encBits) := by
      unfold nativePivotEncoding
      fun_prop
    have hi := ComputableInPolyTime.snd nativePivotEncoding encUnary
    have hrow := ComputableInPolyTime.listGetDWithInput hlist hi []
    have hz : ComputableInPolyTime (fun p : NativePivotInput × ℕ => List.replicate p.1.1 false)
        (encPair nativePivotEncoding encUnary) encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp (by unfold nativePivotEncoding; fun_prop)
    exact ComputableInPolyTime.bool_not.comp (hrow.beq hz)

private theorem nativePivot_getD {n e : ℕ} (v : Fin n → Vector (ZMod 2) e) (j : Fin n) :
    (List.ofFn (fun i => residueBoolWord (v i))).getD j.val [] = residueBoolWord (v j) := by
  have hj : j.val < (List.ofFn fun i => residueBoolWord (v i)).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  simp

private theorem nativeRangeAt {n : ℕ} (j : Fin n) :
    List.range n = List.range j.val ++
      j.val :: (List.range (n - (j.val + 1))).map ((j.val + 1) + ·) := by
  have hn : n = (j.val + 1) + (n - (j.val + 1)) := by have := j.isLt; omega
  calc
    List.range n = List.range ((j.val + 1) + (n - (j.val + 1))) := congrArg List.range hn
    _ = _ := by rw [List.range_add, List.range_succ, List.append_assoc]; rfl

/-- Use the existing field pivot explicitly. The concrete vector type also
has a generic zero instance; spelling out the coefficient zero avoids
accidentally comparing proof terms built from that competing instance. -/
def nativeTypedFirstPivot {h s : ℕ} (m : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some m)
    (v : Fin h → BinaryVerifierSymbol h s)
    (hv : v ≠ fun _ => residueZero (ZMod 2) (fieldExponent h s)) : Fin h :=
  @firstPivot _ (searchedExecutableBinaryField h s m hm) _ h v hv

private theorem nativeTypedFirstPivot_nonzero {h s : ℕ}
    (m : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some m)
    (v : Fin h → BinaryVerifierSymbol h s)
    (hv : v ≠ fun _ => residueZero (ZMod 2) (fieldExponent h s)) :
    v (nativeTypedFirstPivot m hm v hv) ≠ residueZero (ZMod 2) (fieldExponent h s) :=
  @firstPivot_nonzero _ (searchedExecutableBinaryField h s m hm) _ h v hv

theorem nativeFirstPivot_exact {h s : ℕ} (m : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some m)
    (v : Fin h → BinaryVerifierSymbol h s) :
    nativeFirstPivot (fieldExponent h s,List.ofFn (fun i => residueBoolWord (v i))) =
      if hv : v = (fun _ => residueZero (ZMod 2) (fieldExponent h s)) then none
      else some (nativeTypedFirstPivot m hm v hv).val := by
  let rows := List.ofFn (fun i => residueBoolWord (v i))
  let test (i : ℕ) := !(rows.getD i [] == List.replicate (fieldExponent h s) false)
  have ht (i : Fin h) : test i.val = true ↔ v i ≠ residueZero (ZMod 2) (fieldExponent h s) := by
    have hz : List.replicate (fieldExponent h s) false =
        residueBoolWord (residueZero (ZMod 2) (fieldExponent h s)) :=
      nativeBinaryZero_eq_residueBoolWord _
    unfold test rows
    rw [nativePivot_getD v i,hz]
    simp [beq_eq_decide, (residueBoolWord_injective (fieldExponent h s)).eq_iff]
  change (List.range rows.length).find? test = _
  have hr : rows.length = h := by simp [rows]
  rw [hr]
  by_cases hv : v = (fun _ => residueZero (ZMod 2) (fieldExponent h s))
  · rw [dite_eq_left hv, List.find?_eq_none]
    intro i hi hb
    have hi' := List.mem_range.mp hi
    exact ((ht ⟨i,hi'⟩).mp hb) (by rw [hv])
  · rw [dite_eq_right hv, List.find?_eq_some_iff_append]
    let j := nativeTypedFirstPivot m hm v hv
    refine ⟨(ht j).mpr (nativeTypedFirstPivot_nonzero m hm v hv), List.range j.val,
      (List.range (h - (j.val + 1))).map ((j.val + 1) + ·), nativeRangeAt j, ?_⟩
    intro i hi
    have hlt := List.mem_range.mp hi
    have hi' : i < h := hlt.trans j.isLt
    suffices hn : test i ≠ true by cases htest : test i <;> simp_all
    intro hp
    have hne := (ht ⟨i,hi'⟩).mp hp
    have hin : (⟨i,hi'⟩ : Fin h) ∈
        Finset.univ.filter (fun j => v j ≠ residueZero (ZMod 2) (fieldExponent h s)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : j.val ≤ i := by
      unfold j nativeTypedFirstPivot firstPivot
      exact Finset.min'_le _ _ hin
    omega

/-- Public layout size and field width, modulus, checked point, raw direction. -/
abbrev NativeLineScalarInput :=
  (ℕ × ℕ) × (List Bool × (List (List Bool) × List (List Bool)))

def nativeLineScalarEncoding : NativeLineScalarInput ↪ List Bool :=
  encPair nativeEnumerationEncoding (encPair encBits (encPair (encList encBits) (encList encBits)))

/-- Return no scalar for a zero direction, as required by the verifier's
separate exact zero-direction branch. Otherwise divide only at the first pivot. -/
def nativeLineScalar (p : NativeLineScalarInput) : Option (List Bool) :=
  (nativeFirstPivot (p.1.2,p.2.2.2)).map (fun j =>
    nativeBinaryFieldDiv (p.1.1,p.2.1,p.2.2.1.getD j [],p.2.2.2.getD j []))

theorem nativeLineScalar_polytime :
    ComputableInPolyTime nativeLineScalar nativeLineScalarEncoding (encOption encBits) := by
  have hp : ComputableInPolyTime (fun p : NativeLineScalarInput => (p.1.2,p.2.2.2))
      nativeLineScalarEncoding nativePivotEncoding := by
    unfold nativePivotEncoding nativeLineScalarEncoding nativeEnumerationEncoding
    fun_prop
  apply (nativeFirstPivot_polytime.comp hp).optionMapWithInput (f := fun p j =>
    nativeBinaryFieldDiv (p.1.1,p.2.1,p.2.2.1.getD j [],p.2.2.2.getD j []))
  apply nativeBinaryFieldDiv_polytime.comp
  unfold nativeDivisionEncoding nativeMulEncoding nativeLineScalarEncoding nativeEnumerationEncoding
  fun_prop

theorem nativeLineScalar_counted {h s : ℕ} (hs : s ≤ h)
    (m : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some m)
    (z v : Fin h → BinaryVerifierSymbol h s) :
    nativeLineScalar ((h,fieldExponent h s),residueBoolWord m,
      List.ofFn (fun i => residueBoolWord (z i)),List.ofFn (fun i => residueBoolWord (v i))) =
      if hv : v = (fun _ => residueZero (ZMod 2) (fieldExponent h s)) then none else
        let j := nativeTypedFirstPivot m hm v hv
        some (residueBoolWord (chargedResidueDiv m (z j) (v j)).1) := by
  unfold nativeLineScalar
  dsimp only
  rw [nativeFirstPivot_exact m hm v]
  by_cases hv : v = (fun _ => residueZero (ZMod 2) (fieldExponent h s))
  · simp [hv]
  · simp only [dite_eq_right hv, Option.map_some]
    rw [nativePivot_getD, nativePivot_getD,
      nativeBinaryFieldDiv_counted (nativeLayoutFieldBudget_fieldExponent hs)]

end Papers.LowTotalDegree.Tuple
