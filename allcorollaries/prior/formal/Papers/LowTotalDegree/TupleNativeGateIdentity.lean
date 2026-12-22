module

public import Papers.LowTotalDegree.TupleNativeFieldFolds
import Mathlib.Tactic

/-! Native evaluation of the exact eight-term gate factor in the factored
verifier identity. No expanded polynomial or field arithmetic table is used. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM Finset MvPolynomial Cslib.BitString

theorem nativeListOfFn_getD {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  have hi : i.val < (List.ofFn f).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp

theorem nativeResidueSub_word {e : ℕ} (m : Vector (ZMod 2) (e + 1))
    (a b : Vector (ZMod 2) e) :
    nativeResidueAddition (residueBoolWord a,residueBoolWord b) =
      residueBoolWord (chargedFieldExpr m (.sub (.input a) (.input b))).1 :=
  (congrArg Prod.fst (nativeResidueSubtraction_counted m a b)).symm

def nativeFieldBitValue (p : ℕ × Bool) : List Bool :=
  if p.2 then nativeBinaryOne p.1 else List.replicate p.1 false

theorem nativeFieldBitValue_polytime :
    ComputableInPolyTime nativeFieldBitValue (encPair encUnary encBool) encBits := by
  have hp := ComputableInPolyTime.fst encUnary encBool
  exact (ComputableInPolyTime.snd encUnary encBool).ite (nativeBinaryOne_polytime.comp hp)
    ((ComputableInPolyTime.bitsReplicate false).comp hp)

theorem nativeFieldBitValue_exact {h s : ℕ}
    (m : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some m) (b : Bool) :
    let _ := searchedExecutableBinaryField h s m hm
    nativeFieldBitValue (fieldExponent h s,b) =
      residueBoolWord (bitVal (BinaryVerifierSymbol h s) b) := by
  let _ := searchedExecutableBinaryField h s m hm
  cases b
  · exact nativeBinaryZero_eq_residueBoolWord _
  · exact nativeBinaryOne_eq_residueBoolWord _

/-- The three bits in each gate row are in the original `gateBits` order. -/
def nativeGatePatterns : List (List Bool) := List.ofFn (fun r => List.ofFn (gateBits r))

abbrev NativeGateInput := NativeFieldParams × (List Bool × List (List Bool))

def nativeGateEncoding : NativeGateInput ↪ List Bool :=
  encPair nativeFieldParamsEncoding (encPair encBits (encList encBits))

/-- Project the three real wire values or their complements for one Boolean row. -/
def nativeGateSelector (p : NativeGateInput × ℕ) (k : ℕ) : List Bool :=
  let x := p.1.2.2.getD k []
  if (nativeGatePatterns.getD p.2 []).getD k false then x
  else nativeResidueAddition (nativeBinaryOne p.1.1.1,x)

theorem nativeGateSelector_polytime :
    ComputableInPolyTime (fun p : (NativeGateInput × ℕ) × ℕ => nativeGateSelector p.1 p.2)
      (encPair (encPair nativeGateEncoding encUnary) encUnary) encBits := by
  let enc := encPair (encPair nativeGateEncoding encUnary) encUnary
  have hcoords : ComputableInPolyTime
      (fun p : (NativeGateInput × ℕ) × ℕ => p.1.1.2.2) enc (encList encBits) := by
    unfold enc nativeGateEncoding
    fun_prop
  have hr : ComputableInPolyTime
      (fun p : (NativeGateInput × ℕ) × ℕ => p.1.2) enc encUnary := by unfold enc; fun_prop
  have hk := ComputableInPolyTime.snd (encPair nativeGateEncoding encUnary) encUnary
  have hpattern := ComputableInPolyTime.listGetDWithInput
    (encA := encBits) (ComputableInPolyTime.const nativeGatePatterns) hr []
  have hbit := ComputableInPolyTime.bitsGetDWithInput hpattern hk false
  have hx := ComputableInPolyTime.listGetDWithInput hcoords hk []
  have he : ComputableInPolyTime (fun p : (NativeGateInput × ℕ) × ℕ => p.1.1.1.1)
      enc encUnary := by unfold enc nativeGateEncoding nativeFieldParamsEncoding; fun_prop
  exact hbit.ite hx
    (ComputableInPolyTime.bitsZipWithInput Bool.xor (nativeBinaryOne_polytime.comp he) hx)

def nativeGateTerm (p : NativeGateInput × ℕ) : List Bool :=
  nativeBinaryFieldMul (p.1.1.2,nativeFieldBitValue (p.1.1.1,p.1.2.1.getD p.2 false),
    nativeFieldFold ((true,p.1.1),(List.range 3).map (nativeGateSelector p)))

theorem nativeGateTerm_polytime :
    ComputableInPolyTime nativeGateTerm (encPair nativeGateEncoding encUnary) encBits := by
  let enc := encPair nativeGateEncoding encUnary
  have hs : ComputableInPolyTime (fun p : NativeGateInput × ℕ =>
      (List.range 3).map (nativeGateSelector p)) enc (encList encBits) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const (List.range 3))
      nativeGateSelector_polytime
  have hp : ComputableInPolyTime (fun p : NativeGateInput × ℕ => (true,p.1.1))
      enc nativeFieldFoldContextEncoding := by
    unfold enc nativeGateEncoding nativeFieldFoldContextEncoding
    fun_prop
  have hmask : ComputableInPolyTime
      (fun p : NativeGateInput × ℕ => (p.1.1.1,p.1.2.1.getD p.2 false))
      enc (encPair encUnary encBool) := by
    unfold enc nativeGateEncoding nativeFieldParamsEncoding
    fun_prop
  have hmod : ComputableInPolyTime (fun p : NativeGateInput × ℕ => p.1.1.2)
      enc encBits := by unfold enc nativeGateEncoding nativeFieldParamsEncoding; fun_prop
  exact nativeBinaryFieldMul_polytime.comp (hmod.prod
    ((nativeFieldBitValue_polytime.comp hmask).prod (nativeFieldFold_polytime.comp (hp.prod hs))))

/-- Sum the eight original factors, left to right in the existing row order. -/
def nativeGateIdentity (p : NativeGateInput) : List Bool :=
  nativeFieldFold ((false,p.1),(List.range 8).map (fun r => nativeGateTerm (p,r)))

theorem nativeGateIdentity_polytime :
    ComputableInPolyTime nativeGateIdentity nativeGateEncoding encBits := by
  have hp : ComputableInPolyTime (fun p : NativeGateInput => (false,p.1))
      nativeGateEncoding nativeFieldFoldContextEncoding := by
    unfold nativeGateEncoding nativeFieldFoldContextEncoding
    fun_prop
  have ht := ComputableInPolyTime.mapWithInput (f := fun p r => nativeGateTerm (p,r))
    (ComputableInPolyTime.const (List.range 8)) nativeGateTerm_polytime
  exact nativeFieldFold_polytime.comp (hp.prod ht)

def nativeGateAcceptanceRows {I : Type} {n : ℕ} (G : CircuitCheck I n) (j : Fin n) : List Bool :=
  List.ofFn (fun r => decide (gateBits r 2 = G.gate j (gateBits r 0) (gateBits r 1)))

set_option maxHeartbeats 900000 in
-- The canonical executable field projections are reduced only in the exactness proof.
theorem nativeGateIdentity_counted {h s n : ℕ}
    (m : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some m)
    (G : CircuitCheck (Fin h) n) (z : Fin h → BinaryVerifierSymbol h s) (j : Fin n) :
    let _ := searchedExecutableBinaryField h s m hm
    nativeGateIdentity ((fieldExponent h s,residueBoolWord m),nativeGateAcceptanceRows G j,
      List.ofFn (fun k => residueBoolWord (z (G.wire j k)))) =
      residueBoolWord (chargedFieldExpr m (executableGateExpr G z j)).1 := by
  let _ := searchedExecutableBinaryField h s m hm
  let input : NativeGateInput :=
    ((fieldExponent h s,residueBoolWord m),nativeGateAcceptanceRows G j,
      List.ofFn (fun k => residueBoolWord (z (G.wire j k))))
  let f (r : Fin 8) (k : Fin 3) : FieldCheckExpr (BinaryVerifierSymbol h s) :=
    if gateBits r k then .input (z (G.wire j k))
    else .sub (.input 1) (.input (z (G.wire j k)))
  let t (r : Fin 8) : FieldCheckExpr (BinaryVerifierSymbol h s) :=
    .mul (.input (bitVal (BinaryVerifierSymbol h s)
      (decide (gateBits r 2 = G.gate j (gateBits r 0) (gateBits r 1)))))
      (.mulFin 3 (f r))
  have hcols (r : Fin 8) :
      (List.range 3).map (nativeGateSelector (input,r.val)) =
        List.ofFn (fun k => residueBoolWord (chargedFieldExpr m (f r k)).1) := by
    apply List.ext_getElem (by simp)
    intro k hk hk'
    have hk₀ : k < 3 := by simpa using hk
    let k₀ : Fin 3 := ⟨k,hk₀⟩
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change nativeGateSelector (input,r.val) k₀.val =
      residueBoolWord (chargedFieldExpr m (f r k₀)).1
    unfold nativeGateSelector input nativeGatePatterns
    dsimp only
    rw [nativeListOfFn_getD (fun q => List.ofFn (gateBits q)) r,
      nativeListOfFn_getD (gateBits r) k₀, nativeListOfFn_getD _ k₀]
    by_cases hkbit : gateBits r k₀ = true
    · simp [hkbit, f, chargedFieldExpr]
    · simp only [hkbit, f]
      rw [nativeBinaryOne_eq_residueBoolWord]
      exact nativeResidueSub_word m (residueOne (ZMod 2) (fieldExponent h s)) (z (G.wire j k₀))
  have hrow (r : Fin 8) :
      nativeGateTerm (input,r.val) = residueBoolWord (chargedFieldExpr m (t r)).1 := by
    unfold nativeGateTerm
    dsimp only
    rw [hcols r]
    change nativeBinaryFieldMul (residueBoolWord m,_,_) = _
    have hm₀ : input.2.1.getD r.val false =
        decide (gateBits r 2 = G.gate j (gateBits r 0) (gateBits r 1)) :=
      nativeListOfFn_getD
        (fun r => decide (gateBits r 2 = G.gate j (gateBits r 0) (gateBits r 1))) r false
    rw [hm₀, nativeFieldBitValue_exact m hm, nativeFieldFold_mul_counted m hm,
      nativeBinaryFieldMul_counted]
    rfl
  change nativeGateIdentity input = residueBoolWord (chargedFieldExpr m (.addFin 8 t)).1
  have ht : (List.range 8).map (fun r => nativeGateTerm (input,r)) =
      List.ofFn (fun r => residueBoolWord (chargedFieldExpr m (t r)).1) := by
    apply List.ext_getElem (by simp)
    intro r hr hr'
    have hr₀ : r < 8 := by simpa using hr
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact hrow ⟨r,hr₀⟩
  unfold nativeGateIdentity
  rw [ht]
  exact nativeFieldFold_add_counted m hm t

end Papers.LowTotalDegree.Tuple
