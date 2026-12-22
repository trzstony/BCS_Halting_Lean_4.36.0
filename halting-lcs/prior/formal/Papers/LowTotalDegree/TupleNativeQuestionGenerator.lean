module

public import Papers.LowTotalDegree.TupleNativeQuestionPayload
public import Papers.LowTotalDegree.TupleNativeLineQuestion
public import Papers.LowTotalDegree.TupleNativeDrawUniform
import Mathlib.Tactic

/-! Native question packets with the exact public tag and address layout.
The original left/right codecs are explicit polynomial-time inputs. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram

abbrev NativeQuestionGenInput := (NativeFieldParams × List (ℕ × ℕ)) × NativeSampledDraw

def nativeQuestionGenEncoding : NativeQuestionGenInput ↪ List Bool :=
  encPair (encPair nativeFieldParamsEncoding (encList nativeEnumerationEncoding))
    nativeSampledDrawEncoding

def nativeQuestionTag (p : NativeQuestionGenInput) : List Bool :=
  (List.ofFn (fun t : Fin 8 => nativeBoolPacket (List.ofFn (eightTagBits t)))).getD p.2.2.1 []

theorem nativeQuestionTag_polytime :
    ComputableInPolyTime nativeQuestionTag nativeQuestionGenEncoding encBits := by
  have ht : ComputableInPolyTime (fun p : NativeQuestionGenInput => p.2.2.1)
      nativeQuestionGenEncoding encUnary := by
    unfold nativeQuestionGenEncoding nativeSampledDrawEncoding
    fun_prop
  exact ComputableInPolyTime.listGetDWithInput (encA := encBits)
    (ComputableInPolyTime.const (List.ofFn
      (fun t : Fin 8 => nativeBoolPacket (List.ofFn (eightTagBits t))))) ht []

def nativeQuestionAddress (p : NativeQuestionGenInput) : List Bool :=
  (nativeAddressSlice (p.1.2.getD (p.2.2.1 - 1) (0,0),p.2.2.2.1)).flatten

theorem nativeQuestionAddress_polytime :
    ComputableInPolyTime nativeQuestionAddress nativeQuestionGenEncoding encBits := by
  have hwidths : ComputableInPolyTime (fun p : NativeQuestionGenInput => p.1.2)
      nativeQuestionGenEncoding (encList nativeEnumerationEncoding) := by
    unfold nativeQuestionGenEncoding
    fun_prop
  have hi : ComputableInPolyTime (fun p : NativeQuestionGenInput => p.2.2.1 - 1)
      nativeQuestionGenEncoding encUnary := by
    unfold nativeQuestionGenEncoding nativeSampledDrawEncoding
    fun_prop
  have hz : ComputableInPolyTime (fun p : NativeQuestionGenInput => p.2.2.2.1)
      nativeQuestionGenEncoding (encList encBits) := by
    unfold nativeQuestionGenEncoding nativeSampledDrawEncoding
    fun_prop
  exact ComputableInPolyTime.bitsFlatten (nativeAddressSlice_polytime.comp
    ((ComputableInPolyTime.listGetDWithInput hwidths hi (0,0)).prod hz))

def nativeQuestionLineTail (p : NativeQuestionGenInput) : List Bool :=
  p.2.1 ++ p.2.2.2.2.flatten ++
    (nativeLineRepresentative ((p.2.2.2.1.length,p.1.1.1),p.1.1.2,p.2.2.2)).flatten

theorem nativeQuestionLineTail_polytime :
    ComputableInPolyTime nativeQuestionLineTail nativeQuestionGenEncoding encBits := by
  have hi : ComputableInPolyTime (fun p : NativeQuestionGenInput =>
      ((p.2.2.2.1.length,p.1.1.1),p.1.1.2,p.2.2.2)) nativeQuestionGenEncoding
      nativeLineScalarEncoding := by
    unfold nativeQuestionGenEncoding nativeSampledDrawEncoding nativeLineScalarEncoding
      nativeFieldParamsEncoding nativeEnumerationEncoding
    fun_prop
  have hu : ComputableInPolyTime (fun p : NativeQuestionGenInput => p.2.1)
      nativeQuestionGenEncoding encBits := by
    unfold nativeQuestionGenEncoding nativeSampledDrawEncoding
    fun_prop
  have hv : ComputableInPolyTime (fun p : NativeQuestionGenInput => p.2.2.2.2)
      nativeQuestionGenEncoding (encList encBits) := by
    unfold nativeQuestionGenEncoding nativeSampledDrawEncoding
    fun_prop
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend hu (ComputableInPolyTime.bitsFlatten hv))
    (ComputableInPolyTime.bitsFlatten (nativeLineRepresentative_polytime.comp hi))

def nativeAliceQuestion (left right : List Bool → List Bool)
    (p : NativeQuestionGenInput) : List Bool :=
  let t := p.2.2.1
  nativeQuestionTag p ++
    if t = 0 then nativeQuestionLineTail p
    else if t ≤ 5 then (if t = 1 then left p.2.1 else if t = 2 then right p.2.1 else p.2.1) ++
      nativeQuestionAddress p
    else []

theorem nativeAliceQuestion_polytime {left right : List Bool → List Bool}
    (hl : ComputableInPolyTime left encBits encBits)
    (hr : ComputableInPolyTime right encBits encBits) :
    ComputableInPolyTime (nativeAliceQuestion left right) nativeQuestionGenEncoding encBits := by
  have ht : ComputableInPolyTime (fun p : NativeQuestionGenInput => p.2.2.1)
      nativeQuestionGenEncoding encUnary := by
    unfold nativeQuestionGenEncoding nativeSampledDrawEncoding
    fun_prop
  have hu : ComputableInPolyTime (fun p : NativeQuestionGenInput => p.2.1)
      nativeQuestionGenEncoding encBits := by
    unfold nativeQuestionGenEncoding nativeSampledDrawEncoding
    fun_prop
  have hz := ht.beq (ComputableInPolyTime.const 0)
  have hone := ht.beq (ComputableInPolyTime.const 1)
  have htwo := ht.beq (ComputableInPolyTime.const 2)
  have hpred := ComputableInPolyTime.unary_le' ht (ComputableInPolyTime.const 5)
  have hprefix := hone.ite (hl.comp hu) (htwo.ite (hr.comp hu) hu)
  have htail := hz.ite nativeQuestionLineTail_polytime
    (hpred.ite (ComputableInPolyTime.bitsAppend hprefix nativeQuestionAddress_polytime)
      (ComputableInPolyTime.const []))
  refine (ComputableInPolyTime.bitsAppend nativeQuestionTag_polytime htail).of_enc_eq (fun p => ?_)
  simp only [nativeAliceQuestion, Function.comp_apply, beq_eq_decide, decide_eq_true_eq]

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin h → Bits

def nativeTypedQuestionGenInput (modulus : Vector (ZMod 2) (E + 1))
    (u : BinaryWord (Fin k)) (z v : Pt) (t : Fin 8) : NativeQuestionGenInput :=
  (((E,residueBoolWord modulus),List.ofFn (fun i => (nativeAddressBase m i,m i))),
    nativeTypedDrawResult (m := m) (s := s) u z v t)

theorem nativeQuestionTag_typed (modulus : Vector (ZMod 2) (E + 1))
    (u : BinaryWord (Fin k)) (z v : Pt) (t : Fin 8) :
    nativeQuestionTag (nativeTypedQuestionGenInput (m := m) (s := s) modulus u z v t) =
      nativeBoolPacket (List.ofFn (eightTagBits t)) :=
  nativeListOfFn_getD _ t []

theorem nativeQuestionAddress_typed (modulus : Vector (ZMod 2) (E + 1))
    (u : BinaryWord (Fin k)) (z v : Pt) (i : Fin 5) :
    nativeQuestionAddress (nativeTypedQuestionGenInput (m := m) (s := s) modulus u z v
      (predictionTag i)) =
      nativeBoolPacket (binaryCoefficientPacket (z ∘ (canonicalFiveLayout m s).address i)) := by
  unfold nativeQuestionAddress nativeTypedQuestionGenInput nativeTypedDrawResult
  dsimp only
  have hi : (predictionTag i).val - 1 = i.val := Nat.add_sub_cancel _ _
  rw [hi, nativeListOfFn_getD _ i, nativeAddressSlice_typed, nativeFlattenCoefficientRows]
  rfl

theorem nativeQuestionLineTail_typed (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus) (u : BinaryWord (Fin k)) (z v : Pt) (t : Fin 8) :
    let _ := searchedExecutableBinaryField h s modulus hm
    nativeQuestionLineTail (nativeTypedQuestionGenInput (m := m) (s := s) modulus u z v t) =
      nativeBoolPacket (List.ofFn u ++ binaryCoefficientPacket v ++
        binaryCoefficientPacket
          (chargedLineRepresentative (chargedFieldExpr modulus) E v z).1) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  have hs : s ≤ h := by unfold wireCount; omega
  unfold nativeQuestionLineTail nativeTypedQuestionGenInput nativeTypedDrawResult
  simp only [List.length_ofFn]
  rw [nativeLineRepresentative_counted hs modulus hm]
  simp only [nativeFlattenCoefficientRows, nativeBoolPacket_append]

/-- The source functions are used only in their selected prediction branches.
The native wire copies disclose exactly the original branch-specific data. -/
theorem nativeAliceQuestion_counted (W : BinaryDrawSource m s k X Y)
    (encodeLeft : X → List (ZMod 2)) (encodeRight : Y → List (ZMod 2))
    (left right : List Bool → List Bool)
    (hl : ∀ u, left (nativeBoolPacket (List.ofFn u)) =
      nativeBoolPacket (encodeLeft (W.left u).1))
    (hr : ∀ u, right (nativeBoolPacket (List.ofFn u)) =
      nativeBoolPacket (encodeRight (W.right u).1))
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (u : BinaryWord (Fin k)) (z v : Pt) (t : Fin 8) :
    nativeAliceQuestion left right (nativeTypedQuestionGenInput (m := m) (s := s) modulus u z v t) =
      nativeBoolPacket (binaryAlicePacket encodeLeft encodeRight
        (chargedBinaryQuestion W modulus hm u z v t).1) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let p := nativeTypedQuestionGenInput (m := m) (s := s) modulus u z v t
  change nativeAliceQuestion left right p = _
  unfold nativeAliceQuestion
  have ha : nativeQuestionTag p = nativeBoolPacket (List.ofFn (eightTagBits t)) :=
    nativeQuestionTag_typed modulus u z v t
  rw [ha]
  change nativeBoolPacket (List.ofFn (eightTagBits t)) ++
    (if t.val = 0 then nativeQuestionLineTail p
    else if t.val ≤ 5 then (if t.val = 1 then left (nativeBoolPacket (List.ofFn u))
      else if t.val = 2 then right (nativeBoolPacket (List.ofFn u))
      else nativeBoolPacket (List.ofFn u)) ++ nativeQuestionAddress p else []) = _
  by_cases ht₀ : t.val = 0
  · have ht : t = 0 := Fin.ext ht₀
    rw [ite_eq_left ht₀]
    simp only [chargedBinaryQuestion, dite_eq_left ht]
    unfold p
    rw [nativeQuestionLineTail_typed (m := m) (s := s) modulus hm u z v t, ht]
    simp only [binaryAlicePacket, nativeBoolPacket_append, List.append_assoc]
  · have ht : t ≠ 0 := fun e => ht₀ (congrArg Fin.val e)
    rw [ite_eq_right ht₀]
    by_cases hpred : t.val ≤ 5
    · let i : Fin 5 := ⟨t.val - 1, by omega⟩
      have he : predictionTag i = t := Fin.ext (by
        change t.val - 1 + 1 = t.val
        omega)
      have haddr := nativeQuestionAddress_typed (m := m) (s := s) modulus u z v i
      rw [he] at haddr
      rw [ite_eq_left hpred]
      unfold p
      rw [haddr,chargedBinaryQuestion_exact,← he,fiveAliceQuestion_prediction,he]
      by_cases hleft : i = 0
      · have ht₁t : t = 1 := by rw [← he,hleft]; rfl
        have ht₁ : t.val = 1 := congrArg Fin.val ht₁t
        rw [ite_eq_left ht₁,hl u,hleft,predictionView_left,ht₁t]
        simp only [binaryAlicePacket, nativeBoolPacket_append, List.append_assoc]
      · by_cases hright : i = 1
        · have ht₂t : t = 2 := by rw [← he,hright]; rfl
          have ht₂ : t.val = 2 := congrArg Fin.val ht₂t
          have ht₁ : t.val ≠ 1 := by rw [ht₂]; decide
          rw [ite_eq_right ht₁,ite_eq_left ht₂,hr u,hright,predictionView_right,ht₂t]
          simp only [binaryAlicePacket, nativeBoolPacket_append, List.append_assoc]
        · have ht₁ : t.val ≠ 1 := fun e => hleft (Fin.ext (by change t.val - 1 = 0; omega))
          have ht₂ : t.val ≠ 2 := fun e => hright (Fin.ext (by change t.val - 1 = 1; omega))
          rw [ite_eq_right ht₁,ite_eq_right ht₂,predictionView_auxiliary _ _ hleft hright]
          simp only [binaryAlicePacket, nativeBoolPacket_append, List.append_assoc, he]
    · simp only [hpred, ite_false, List.append_nil, chargedBinaryQuestion, ht, dite_false,
        binaryAlicePacket]

end Papers.LowTotalDegree.Tuple
