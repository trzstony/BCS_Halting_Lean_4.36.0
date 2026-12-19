module

public import Papers.LowTotalDegree.TupleNativeSuppliedVerifier
import Mathlib.Tactic

/-! The native random tape of the answer reduction is exactly the tag,
source seed, direction, and checked point, in that order. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram

abbrev NativeDrawSeedInput := (ℕ × (ℕ × ℕ)) × List Bool

def nativeDrawSeedEncoding : NativeDrawSeedInput ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary)) encBits

/-- Original source seed, experiment tag, checked point, direction. This
order agrees with the supplied-register verifier after the selected circuit. -/
abbrev NativeSampledDraw := List Bool × (ℕ × (List (List Bool) × List (List Bool)))

def nativeSampledDrawEncoding : NativeSampledDraw ↪ List Bool :=
  encPair encBits (encPair encUnary (encPair (encList encBits) (encList encBits)))

def nativeTagSum (b : Bool × (Bool × Bool)) : ℕ :=
  b.1.toNat + 2 * b.2.1.toNat + 4 * b.2.2.toNat

def nativeFlatTag (w : List Bool) : ℕ :=
  nativeTagSum (w.getD 0 false,w.getD 1 false,w.getD 2 false)

theorem nativeFlatTag_polytime :
    ComputableInPolyTime nativeFlatTag encBits encUnary := by
  have hbit (i : ℕ) :
      ComputableInPolyTime (fun w : List Bool => w.getD i false) encBits encBool :=
    ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const i) false
  exact (ComputableInPolyTime.of_finite (encIn := encPair encBool (encPair encBool encBool))
    (encOut := encUnary) nativeTagSum).comp ((hbit 0).prod ((hbit 1).prod (hbit 2)))

theorem nativeFlatTag_eightTagBits (t : Fin 8) :
    nativeFlatTag (nativeBoolPacket (List.ofFn (eightTagBits t))) = t.val := by
  exact (show ∀ t : Fin 8,
    nativeFlatTag (nativeBoolPacket (List.ofFn (eightTagBits t))) = t.val by decide) t

/-- Reject any complete random tape whose size differs from the public size. -/
def nativeParseDrawSeed (p : NativeDrawSeedInput) : Option NativeSampledDraw :=
  let k := p.1.1
  let h := p.1.2.1
  let e := p.1.2.2
  let w := p.2
  if w.length = 3 + k + h * e + h * e then
    some ((w.drop 3).take k,nativeFlatTag w,
      Cslib.BitString.listRows h e (w.drop (3 + k + h * e)),
      Cslib.BitString.listRows h e (w.drop (3 + k)))
  else none

theorem nativeParseDrawSeed_polytime :
    ComputableInPolyTime nativeParseDrawSeed nativeDrawSeedEncoding
      (encOption nativeSampledDrawEncoding) := by
  let enc := nativeDrawSeedEncoding
  have hh : ComputableInPolyTime (fun p : NativeDrawSeedInput => p.1.2.1) enc encUnary := by
    unfold enc nativeDrawSeedEncoding
    fun_prop
  have he : ComputableInPolyTime (fun p : NativeDrawSeedInput => p.1.2.2) enc encUnary := by
    unfold enc nativeDrawSeedEncoding
    fun_prop
  have hw : ComputableInPolyTime (fun p : NativeDrawSeedInput => p.2) enc encBits := by
    unfold enc nativeDrawSeedEncoding
    fun_prop
  have hl : ComputableInPolyTime
      (fun p : NativeDrawSeedInput => p.2.length == 3 + p.1.1 + p.1.2.1*p.1.2.2 + p.1.2.1*p.1.2.2)
      enc encBool := by unfold enc nativeDrawSeedEncoding; fun_prop
  have hu : ComputableInPolyTime (fun p : NativeDrawSeedInput => (p.2.drop 3).take p.1.1)
      enc encBits := by unfold enc nativeDrawSeedEncoding; fun_prop
  have hz : ComputableInPolyTime (fun p : NativeDrawSeedInput => p.2.drop (3+p.1.1+p.1.2.1*p.1.2.2))
      enc encBits := by unfold enc nativeDrawSeedEncoding; fun_prop
  have hv : ComputableInPolyTime (fun p : NativeDrawSeedInput => p.2.drop (3+p.1.1))
      enc encBits := by unfold enc nativeDrawSeedEncoding; fun_prop
  have hbody : ComputableInPolyTime
      (fun p : NativeDrawSeedInput =>
        ((p.2.drop 3).take p.1.1,nativeFlatTag p.2,
          Cslib.BitString.listRows p.1.2.1 p.1.2.2 (p.2.drop (3 + p.1.1 + p.1.2.1*p.1.2.2)),
          Cslib.BitString.listRows p.1.2.1 p.1.2.2 (p.2.drop (3 + p.1.1))))
      enc nativeSampledDrawEncoding :=
    hu.prod ((nativeFlatTag_polytime.comp hw).prod
      ((ComputableInPolyTime.bitsRowsWithInput hh he hz).prod
        (ComputableInPolyTime.bitsRowsWithInput hh he hv)))
  have h := hl.ite ((ComputableInPolyTime.optionSome _).comp hbody)
    (ComputableInPolyTime.const none)
  exact h.of_enc_eq fun p => by
    simp only [nativeParseDrawSeed, Function.comp_apply, beq_eq_decide, decide_eq_true_eq]

/-- Canonical random word, with row-major coefficients on both point registers. -/
def nativeDrawSeedWord {k h e : ℕ} (u : Fin k → ZMod 2) (z v : Fin h → Vector (ZMod 2) e)
    (t : Fin 8) : List Bool :=
  nativeBoolPacket (List.ofFn (eightTagBits t) ++ List.ofFn u ++
    binaryCoefficientPacket v ++ binaryCoefficientPacket z)

private theorem nativeRows_of_prefix {h e : ℕ} (v z : Fin h → Vector (ZMod 2) e) :
    Cslib.BitString.listRows h e (nativeBoolPacket (binaryCoefficientPacket v ++
      binaryCoefficientPacket z)) = List.ofFn (fun i => residueBoolWord (v i)) := by
  rw [nativeBoolPacket_append]
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [Cslib.BitString.listRows, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hi₀ : i < h := by simpa using hj
  have hrow : Cslib.BitString.listRow e i
      (nativeBoolPacket (binaryCoefficientPacket v) ++
        nativeBoolPacket (binaryCoefficientPacket z)) =
      Cslib.BitString.listRow e i (nativeBoolPacket (binaryCoefficientPacket v)) := by
    apply List.ext_getElem (by simp)
    intro j hj₁ hj₂
    have hj₀ : j < e := by simpa using hj₁
    rw [Cslib.BitString.getElem_listRow hj₀,Cslib.BitString.getElem_listRow hj₀]
    have hidx : i * e + j < (nativeBoolPacket (binaryCoefficientPacket v)).length := by
      simp only [nativeBoolPacket_length, binaryCoefficientPacket_length]
      calc i * e + j < (i + 1) * e := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ h * e := Nat.mul_le_mul_right e hi₀
    have hk : i * e + j < (nativeBoolPacket (binaryCoefficientPacket v) ++
        nativeBoolPacket (binaryCoefficientPacket z)).length := by
      rw [List.length_append]
      omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_append_left hidx]
  rw [hrow]
  have hp := congrArg (fun l : List (List Bool) => l.getD i []) (nativeListRows_coefficientPacket v)
  have hleft : i < (Cslib.BitString.listRows h e
      (nativeBoolPacket (binaryCoefficientPacket v))).length := by simp [hi₀]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hleft, Option.getD_some] at hp
  have hright := nativeListOfFn_getD (fun j => residueBoolWord (v j)) ⟨i,hi₀⟩ []
  rw [hright] at hp
  simpa only [Cslib.BitString.listRows, List.getElem_map, List.getElem_range] using hp

theorem nativeParseDrawSeed_encode {k h e : ℕ} (u : Fin k → ZMod 2)
    (z v : Fin h → Vector (ZMod 2) e) (t : Fin 8) :
    nativeParseDrawSeed ((k,h,e),nativeDrawSeedWord u z v t) =
      some (nativeBoolPacket (List.ofFn u),t.val,List.ofFn (fun i => residueBoolWord (z i)),
        List.ofFn (fun i => residueBoolWord (v i))) := by
  unfold nativeParseDrawSeed nativeDrawSeedWord
  simp only [nativeBoolPacket_length, List.length_append, List.length_ofFn,
    binaryCoefficientPacket_length]
  have ht : (nativeBoolPacket (List.ofFn (eightTagBits t))).length = 3 := by simp
  have hu : (nativeBoolPacket (List.ofFn u)).length = k := by simp
  have hv : (nativeBoolPacket (binaryCoefficientPacket v)).length = h*e := by simp
  simp only [ite_true, nativeBoolPacket_append, List.append_assoc]
  rw [List.drop_left' ht,List.take_left' hu]
  let tape := nativeBoolPacket (List.ofFn (eightTagBits t)) ++
    (nativeBoolPacket (List.ofFn u) ++
      (nativeBoolPacket (binaryCoefficientPacket v) ++
        nativeBoolPacket (binaryCoefficientPacket z)))
  have hdrop : tape.drop (3+k) =
      nativeBoolPacket (binaryCoefficientPacket v) ++
        nativeBoolPacket (binaryCoefficientPacket z) :=
    by unfold tape; rw [← List.drop_drop, List.drop_left' ht, List.drop_left' hu]
  have hdropZ : tape.drop (3+k+h*e) = nativeBoolPacket (binaryCoefficientPacket z) := by
    rw [← List.drop_drop,hdrop,List.drop_left' hv]
  change some (nativeBoolPacket (List.ofFn u),nativeFlatTag tape,_,_) = _
  rw [hdropZ,hdrop]
  rw [nativeListRows_coefficientPacket,← nativeBoolPacket_append,nativeRows_of_prefix]
  have htag : nativeFlatTag (nativeBoolPacket (List.ofFn (eightTagBits t)) ++
      (nativeBoolPacket (List.ofFn u) ++
        (nativeBoolPacket (binaryCoefficientPacket v) ++
        nativeBoolPacket (binaryCoefficientPacket z)))) =
      nativeFlatTag (nativeBoolPacket (List.ofFn (eightTagBits t))) := by
    unfold nativeFlatTag
    congr 1
  rw [htag,nativeFlatTag_eightTagBits]

end Papers.LowTotalDegree.Tuple
