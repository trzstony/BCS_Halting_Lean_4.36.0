module

public import Papers.LowTotalDegree.TupleNativeWireRows
import Mathlib.Tactic

/-! The verifier's Alice and Bob answer parsers on the actual flat wire.
All successful outputs are native coefficient arrays ready for field operations. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

abbrev NativeAliceRows := ℕ × List (List Bool)

def nativeAliceRowsEncoding : NativeAliceRows ↪ List Bool :=
  encPair encUnary (encList encBits)

/-- Parse the exact 00 line, 01 prediction, and 10 dummy packets. A dummy
has no trailing bits and 11 is invalid. -/
def nativeParseAliceReply (p : NativeRowsInput) : Option NativeAliceRows :=
  let layout := p.1
  let wire := p.2
  let tag := wire.take 2
  if tag == [false,false] then
    (nativeParseRows (((5 + layout.1) * (4 * layout.1 + 1),layout.2),wire.drop 2)).map
      (fun words => (0,words))
  else if tag == [false,true] then
    (nativeParseRows ((1,layout.2),wire.drop 2)).map (fun words => (1,words))
  else if wire == [true,false] then some (2,[]) else none

theorem nativeParseAliceReply_polytime :
    ComputableInPolyTime nativeParseAliceReply nativeRowsEncoding
      (encOption nativeAliceRowsEncoding) := by
  have he : ComputableInPolyTime (fun p : NativeRowsInput => p.1.2)
      nativeRowsEncoding encUnary := by unfold nativeRowsEncoding; fun_prop
  have hw : ComputableInPolyTime (fun p : NativeRowsInput => p.2)
      nativeRowsEncoding encBits := by unfold nativeRowsEncoding; fun_prop
  have ht := ComputableInPolyTime.bitsTakeWithInput hw (ComputableInPolyTime.const 2)
  have hd := ComputableInPolyTime.bitsDropWithInput hw (ComputableInPolyTime.const 2)
  have hn : ComputableInPolyTime (fun p : NativeRowsInput => (5 + p.1.1) * (4 * p.1.1 + 1))
      nativeRowsEncoding encUnary := by unfold nativeRowsEncoding; fun_prop
  have hlineIn : ComputableInPolyTime
      (fun p : NativeRowsInput => (((5 + p.1.1) * (4 * p.1.1 + 1),p.1.2),p.2.drop 2))
      nativeRowsEncoding nativeRowsEncoding := (hn.prod he).prod hd
  have hpredIn : ComputableInPolyTime (fun p : NativeRowsInput => ((1,p.1.2),p.2.drop 2))
      nativeRowsEncoding nativeRowsEncoding := ((ComputableInPolyTime.const 1).prod he).prod hd
  have htag (tag : ℕ) : ComputableInPolyTime
      (fun p : NativeRowsInput × List (List Bool) => (tag,p.2))
      (encPair nativeRowsEncoding (encList encBits)) nativeAliceRowsEncoding := by
    unfold nativeAliceRowsEncoding
    fun_prop
  have hline := (nativeParseRows_polytime.comp hlineIn).optionMapWithInput
    (f := fun _ words => (0,words)) (htag 0)
  have hpred := (nativeParseRows_polytime.comp hpredIn).optionMapWithInput
    (f := fun _ words => (1,words)) (htag 1)
  have h := (ht.beq (ComputableInPolyTime.const [false,false])).ite hline
    ((ht.beq (ComputableInPolyTime.const [false,true])).ite hpred
      ((hw.beq (ComputableInPolyTime.const [true,false])).ite
        (ComputableInPolyTime.const (some (2,[]))) (ComputableInPolyTime.const none)))
  refine h.of_enc_eq (fun p => ?_)
  simp only [nativeParseAliceReply, Function.comp_apply]

def nativeParseBobReply (p : NativeRowsInput) : Option (List (List Bool)) :=
  nativeParseRows ((5 + p.1.1,p.1.2),p.2)

theorem nativeParseBobReply_polytime :
    ComputableInPolyTime nativeParseBobReply nativeRowsEncoding (encOption (encList encBits)) := by
  apply nativeParseRows_polytime.comp
  unfold nativeRowsEncoding
  fun_prop

variable {m : Fin 5 → ℕ} {s : ℕ}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s

def nativeTypedAliceRows (a : FiveAnswer Bits h (4 * h)) : NativeAliceRows :=
  match a with
  | .line c => (0,List.ofFn (fun i : Fin ((5 + h) * (4 * h + 1)) =>
      let p := finProdFinEquiv.symm i
      residueBoolWord (c (finSumFinEquiv.symm p.1) p.2)))
  | .predict b => (1,[residueBoolWord b])
  | .dummy => (2,[])

def nativeTypedBobRows (b : AnswerIndex h → Bits) : List (List Bool) :=
  List.ofFn (fun i : Fin (5 + h) => residueBoolWord (b (finSumFinEquiv.symm i)))

private theorem nativeUnpackAliceLine_rows
    (f : Fin ((5 + h) * (4 * h + 1)) → Bits) :
    nativeTypedAliceRows (m := m) (s := s) (.line (unpackAliceLine f)) =
      (0,List.ofFn (fun i => residueBoolWord (f i))) := by
  simp only [nativeTypedAliceRows, unpackAliceLine, Equiv.apply_symm_apply, Prod.eta]

private theorem nativePrediction_rows (f : Fin 1 → Bits) :
    nativeTypedAliceRows (m := m) (s := s) (.predict (f 0)) =
      (1,List.ofFn (fun i => residueBoolWord (f i))) := by
  simp [nativeTypedAliceRows, List.ofFn_succ]

private theorem native_wireBit_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x

/-- The native parser and verifier parser give the same reply on every word,
including each illegal tag and short or overlong payload. -/
theorem nativeParseAliceReply_compatible (word : List (ZMod 2)) :
    nativeParseAliceReply ((h,E),nativeBoolPacket word) =
      (parseBinaryAliceReply (m := m) (s := s) word).map nativeTypedAliceRows := by
  rcases word with _ | ⟨x, _ | ⟨y,r⟩⟩
  · rfl
  · rcases native_wireBit_cases x with rfl | rfl <;> rfl
  rcases native_wireBit_cases x with rfl | rfl <;>
    rcases native_wireBit_cases y with rfl | rfl
  · have hh : nativeBoolPacket (0 :: 0 :: r) = false :: false :: nativeBoolPacket r := rfl
    rw [hh]
    simp [nativeParseAliceReply, nativeParseRows_compatible, parseBinaryAliceReply,
      Option.map_map, Function.comp_def, nativeUnpackAliceLine_rows]
  · have hh : nativeBoolPacket (0 :: 1 :: r) = false :: true :: nativeBoolPacket r := rfl
    rw [hh]
    simp [nativeParseAliceReply, nativeParseRows_compatible, parseBinaryAliceReply,
      Option.map_map, Function.comp_def, nativePrediction_rows]
  · cases r <;> rfl
  · rfl

theorem nativeParseBobReply_compatible (word : List (ZMod 2)) :
    nativeParseBobReply ((h,E),nativeBoolPacket word) =
      (parseBinaryBobReply (m := m) (s := s) word).map nativeTypedBobRows := by
  simp [nativeParseBobReply, nativeParseRows_compatible, parseBinaryBobReply,
    Option.map_map, Function.comp_def, nativeTypedBobRows]

end Papers.LowTotalDegree.Tuple
