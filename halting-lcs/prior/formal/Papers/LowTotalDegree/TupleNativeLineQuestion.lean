module

public import Papers.LowTotalDegree.TupleNativeWirePivot
public import Papers.LowTotalDegree.TupleNativeGateIdentity
public import Papers.LowTotalDegree.TupleChargedLineSampler
import Mathlib.Tactic

/-! Compute the exact visible line representative on native word registers.
The zero direction sends an all-zero point without a field division. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- The shared first-pivot scalar multiplies the direction, then the
original coefficient subtraction is performed in characteristic two. -/
def nativeRepresentativeRow (p : NativeLineScalarInput × List Bool) (i : ℕ) : List Bool :=
  nativeResidueAddition (p.1.2.2.1.getD i [],
    nativeBinaryFieldMul (p.1.2.1,p.2,p.1.2.2.2.getD i []))

theorem nativeRepresentativeRow_polytime :
    ComputableInPolyTime
      (fun p : (NativeLineScalarInput × List Bool) × ℕ => nativeRepresentativeRow p.1 p.2)
      (encPair (encPair nativeLineScalarEncoding encBits) encUnary) encBits := by
  let enc := encPair (encPair nativeLineScalarEncoding encBits) encUnary
  have hz : ComputableInPolyTime
      (fun p : (NativeLineScalarInput × List Bool) × ℕ => p.1.1.2.2.1.getD p.2 [])
      enc encBits := by
    unfold enc nativeLineScalarEncoding
    fun_prop
  have hp : ComputableInPolyTime
      (fun p : (NativeLineScalarInput × List Bool) × ℕ =>
        (p.1.1.2.1,p.1.2,p.1.1.2.2.2.getD p.2 []))
      enc nativeMulEncoding := by
    unfold enc nativeLineScalarEncoding nativeMulEncoding
    fun_prop
  exact ComputableInPolyTime.bitsZipWithInput Bool.xor hz (nativeBinaryFieldMul_polytime.comp hp)

def nativeLineRepresentative (p : NativeLineScalarInput) : List (List Bool) :=
  (nativeLineScalar p).elim (List.replicate p.2.2.1.length (List.replicate p.1.2 false))
    (fun x => (List.range p.2.2.1.length).map (nativeRepresentativeRow (p,x)))

theorem nativeLineRepresentative_polytime :
    ComputableInPolyTime nativeLineRepresentative nativeLineScalarEncoding (encList encBits) := by
  have hn : ComputableInPolyTime (fun p : NativeLineScalarInput => p.2.2.1.length)
      nativeLineScalarEncoding encUnary := by unfold nativeLineScalarEncoding; fun_prop
  have he : ComputableInPolyTime (fun p : NativeLineScalarInput => p.1.2)
      nativeLineScalarEncoding encUnary := by
    unfold nativeLineScalarEncoding nativeEnumerationEncoding
    fun_prop
  have hz := ComputableInPolyTime.replicate hn ((ComputableInPolyTime.bitsReplicate false).comp he)
  have hi := ComputableInPolyTime.range.comp (hn.comp
    (ComputableInPolyTime.fst nativeLineScalarEncoding encBits))
  have hb := ComputableInPolyTime.mapWithInput
    (f := nativeRepresentativeRow) hi nativeRepresentativeRow_polytime
  have h := nativeLineScalar_polytime.optionElimWithInput
    (body := fun (p : NativeLineScalarInput) x =>
      (List.range p.2.2.1.length).map (nativeRepresentativeRow (p,x))) hz hb
  exact h

theorem nativeLineRepresentative_counted {h s : ℕ} (hs : s ≤ h)
    (m : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some m)
    (v z : Fin h → BinaryVerifierSymbol h s) :
    let _ := searchedExecutableBinaryField h s m hm
    nativeLineRepresentative ((h,fieldExponent h s),residueBoolWord m,
      List.ofFn (fun i => residueBoolWord (z i)),List.ofFn (fun i => residueBoolWord (v i))) =
      List.ofFn (fun i => residueBoolWord
        ((chargedLineRepresentative (chargedFieldExpr m) (fieldExponent h s) v z).1 i)) := by
  let _ := searchedExecutableBinaryField h s m hm
  unfold nativeLineRepresentative chargedLineRepresentative
  dsimp only
  rw [nativeLineScalar_counted hs m hm]
  split
  · rename_i hv
    have hzero : List.replicate (fieldExponent h s) false =
        residueBoolWord (residueZero (ZMod 2) (fieldExponent h s)) :=
      nativeBinaryZero_eq_residueBoolWord _
    split
    · have hlen : (List.ofFn (fun i => residueBoolWord (z i))).length = h := by simp
      simp only [hlen, Option.elim_none]
      apply List.ext_getElem (by simp)
      intro i hi hj
      simp only [List.getElem_replicate,List.getElem_ofFn]
      exact hzero
    · rename_i hn
      exact False.elim (hn hv)
  · rename_i hv
    let j := nativeTypedFirstPivot m hm v hv
    split
    · rename_i hn
      exact False.elim (hv hn)
    · let E := fieldExponent h s
      let x := (chargedResidueDiv m (z j) (v j)).1
      let p : NativeLineScalarInput := ((h,E),residueBoolWord m,
        List.ofFn (fun i => residueBoolWord (z i)),List.ofFn (fun i => residueBoolWord (v i)))
      have hlen : (List.ofFn (fun i => residueBoolWord (z i))).length = h := by simp
      simp only [Option.elim_some,hlen]
      apply List.ext_getElem (by simp)
      intro i hi hj
      have hi₀ : i < h := by simpa using hi
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      let j₀ : Fin h := ⟨i,hi₀⟩
      let f (j : Fin h) := chargedFieldExpr m
        (.sub (.input (z j)) (.mul (.input x) (.input (v j))))
      change nativeRepresentativeRow (p,residueBoolWord x) j₀.val =
        residueBoolWord ((Vector.ofFn f).get j₀).1
      have hh : (Vector.ofFn f).get j₀ = f j₀ := Vector.getElem_ofFn j₀.isLt
      rw [hh]
      unfold f
      unfold nativeRepresentativeRow p
      dsimp only
      rw [nativeListOfFn_getD _ j₀,nativeListOfFn_getD _ j₀,nativeBinaryFieldMul_counted,
        nativeResidueSub_word m]
      rfl

end Papers.LowTotalDegree.Tuple
