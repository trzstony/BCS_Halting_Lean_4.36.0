import NativeEmitterPrimitives
import NativeRowSyntax
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Tactic

/-! Polynomial-time certificates in the existing deterministic multitape
Turing-machine bit model for the full post-base row emitter. Once k is
fixed, the outer incidence enumeration and all inner masks are executed
within a polynomial in the size of the explicitly encoded base list. -/

namespace HaltingLCS.NativeRowEmitter

open Turing.MultiTapeTM ComputableInPolyTime
open ExplicitCompiler NativeEmitterPrimitives NativeRowSyntax

abbrev rowEncoding : BaseWord ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encBool))
abbrev tableEncoding : Table ↪ List Bool := encList rowEncoding
abbrev incEncoding : IncWord ↪ List Bool := encList encUnary
abbrev nameEncoding : NameWord ↪ List Bool := encPair encNat (encPair (encList encNat) encNat)
abbrev finalEncoding : FinalWord ↪ List Bool := encPair nameEncoding
  (encPair nameEncoding (encPair nameEncoding encBool))
abbrev transEncoding : TransposeInput ↪ List Bool := encPair incEncoding encNat
abbrev offsetEncoding : OffsetInput ↪ List Bool := encPair tableEncoding (encPair incEncoding encNat)
abbrev compareEncoding : CompareInput ↪ List Bool :=
  encPair tableEncoding (encPair incEncoding (encPair encNat encNat))

private theorem andCost :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2) (encPair encBool encBool) encBool :=
  of_finite _

private theorem xorCost :
    ComputableInPolyTime (fun p : Bool × Bool => Bool.xor p.1 p.2) (encPair encBool encBool) encBool :=
  of_finite _

private theorem testBitZeroCost :
    ComputableInPolyTime (fun n : ℕ => n.testBit 0) encNat encBool := by
  simp only [Nat.testBit_zero]
  exact (binary_mod' id' (const 2)).decide_eq' (const 1)

private theorem readRowCost : ComputableInPolyTime (fun p : Table × ℕ => readRow p.1 p.2)
    (encPair tableEncoding encUnary) rowEncoding :=
  listGetDWithInput (fst tableEncoding encUnary)
    ((unary_div_const 3).comp (snd tableEncoding encUnary)) default

private theorem readVarCost : ComputableInPolyTime readVar (encPair tableEncoding encUnary) encNat := by
  have h0 := (fst encNat (encPair encNat (encPair encNat encBool))).comp readRowCost
  have hrest := (snd encNat (encPair encNat (encPair encNat encBool))).comp readRowCost
  have h1 := (fst encNat (encPair encNat encBool)).comp hrest
  have h3 := (snd encNat (encPair encNat encBool)).comp hrest
  have h2 := (fst encNat encBool).comp h3
  have hs := unary_mod' (snd tableEncoding encUnary) (const 3)
  change ComputableInPolyTime (fun p : Table × ℕ =>
    if p.2 % 3 = 0 then (readRow p.1 p.2).1
    else if p.2 % 3 = 1 then (readRow p.1 p.2).2.1 else (readRow p.1 p.2).2.2.1) _ _
  simpa only [decide_eq_true_eq, Function.comp_def] using
    ((hs.decide_eq' (const 0)).ite h0 ((hs.decide_eq' (const 1)).ite h1 h2))

private theorem transposePieceCost : ComputableInPolyTime transposePiece encUnary encNat := by
  have hn := id' (encIn := encUnary)
  change ComputableInPolyTime (fun s : ℕ => if s = 0 then 1 else if s = 1 then 2 else 3) _ _
  simpa only [decide_eq_true_eq] using
    ((hn.decide_eq' (const 0)).ite (const (encOut := encNat) 1)
      ((hn.decide_eq' (const 1)).ite (const 2) (const 3)))

theorem transposeFixedCost (k : ℕ) :
    ComputableInPolyTime (transposeFixed k) transEncoding encNat := by
  induction k with
  | zero => exact const 0
  | succ k ih =>
    have hl := fst incEncoding encNat
    have hs := snd incEncoding encNat
    have hi := (headD (encA := encUnary) (encL := incEncoding) 0).comp hl
    have ht := (listTail encUnary).comp hl
    have hm := binary_div' hs (const 2)
    have hp := transposePieceCost.comp (unary_mod' hi (const 3))
    have hbit := testBitZeroCost.comp hs
    have hh := binary_mul' (const 4) (ih.comp (ht.prod hm))
    have hz := binary_add' (hbit.ite hp (const 0)) hh
    change ComputableInPolyTime (fun p : TransposeInput =>
      (if p.2.testBit 0 then transposePiece (p.1.headD 0 % 3) else 0) +
        4 * transposeFixed k (p.1.tail, p.2 / 2)) _ _
    simpa only [Function.comp_def] using hz

theorem offsetFixedCost (k : ℕ) :
    ComputableInPolyTime (offsetFixed k) offsetEncoding encBool := by
  induction k with
  | zero => exact const false
  | succ k ih =>
    have hb := fst tableEncoding (encPair incEncoding encNat)
    have hz := snd tableEncoding (encPair incEncoding encNat)
    have hl := (fst incEncoding encNat).comp hz
    have hs := (snd incEncoding encNat).comp hz
    have hi := (headD (encA := encUnary) (encL := incEncoding) 0).comp hl
    have ht := (listTail encUnary).comp hl
    have hm := binary_div' hs (const 2)
    have hguard := (unary_mod' hi (const 3)).beq (const 2)
    have hRow := readRowCost.comp (hb.prod hi)
    have hrest := (snd encNat (encPair encNat (encPair encNat encBool))).comp hRow
    have htail := (snd encNat (encPair encNat encBool)).comp hrest
    have hrhs := (snd encNat encBool).comp htail
    have hleft := testBitZeroCost.comp hs
    have hr := andCost.comp (hguard.prod hrhs)
    have htest := andCost.comp (hleft.prod hr)
    have hrec := ih.comp (hb.prod (ht.prod hm))
    change ComputableInPolyTime (fun p : OffsetInput =>
      Bool.xor (p.2.2.testBit 0 && p.2.1.headD 0 % 3 == 2 &&
        (readRow p.1 (p.2.1.headD 0)).2.2.2)
          (offsetFixed k (p.1, p.2.1.tail, p.2.2 / 2))) _ _
    simpa only [Function.comp_def, Bool.and_assoc] using xorCost.comp (htest.prod hrec)

theorem comparisonWordCost (k : ℕ) :
    ComputableInPolyTime (comparisonWord k) compareEncoding finalEncoding := by
  have hb := fst tableEncoding (encPair incEncoding (encPair encNat encNat))
  have hr := snd tableEncoding (encPair incEncoding (encPair encNat encNat))
  have hi := (fst incEncoding (encPair encNat encNat)).comp hr
  have hs := (snd incEncoding (encPair encNat encNat)).comp hr
  have hleft := (fst encNat encNat).comp hs
  have hright := (snd encNat encNat).comp hs
  have hcol := unary_to_binary.comp
    ((unary_div_const 3).comp (snd compareEncoding encUnary))
  have hrows := mapWith hcol (id' (encIn := compareEncoding)) hi
  have hvars := mapWith readVarCost hb hi
  have htrans := (transposeFixedCost k).comp (hi.prod hright)
  have hshift := binary_xor' hleft htrans
  have hoff := (offsetFixedCost k).comp (hb.prod (hi.prod hright))
  exact (const (encOut := encNat) 0).prod (hrows.prod hleft) |>.prod
    (((const (encOut := encNat) 1).prod (hrows.prod hshift)).prod
      (((const (encOut := encNat) 2).prod (hvars.prod hright)).prod hoff))

/-- The entire explicit final emission is polynomial time for every fixed
k, on the actual framed binary list encoding of base rows. -/
theorem emitWords_polytime (k : ℕ) :
    ComputableInPolyTime (emitWords k) tableEncoding (encList finalEncoding) := by
  have hm := unary_mul' (const 3) (length_list rowEncoding)
  have hi := (tuples_polytime k).comp hm
  apply flatMapWithInput hi
  apply flatMapConst (List.range (2 ^ (2 * k)))
  intro h _
  apply mapConst (List.range (2 ^ k))
  intro s _
  exact (comparisonWordCost k).comp
    ((fst tableEncoding incEncoding).prod
      ((snd tableEncoding incEncoding).prod
        ((const (encOut := encNat) h).prod (const (encOut := encNat) s))))

/-- Exact executable output, including occurrence order, is polynomial
time in this native machine model. The typed output is just a fixed
numeric packet representation of the original row names and RHS. -/
theorem explicit_final_emitter_polytime (k : ℕ) :
    ComputableInPolyTime (fun rows : Table => (emit (baseArray rows) k).map encodeFinal)
      tableEncoding (encList finalEncoding) := by
  have he : emitWords k = fun rows => (emit (baseArray rows) k).map encodeFinal :=
    funext (emitWords_exact k)
  rw [← he]
  exact emitWords_polytime k

end HaltingLCS.NativeRowEmitter

#print axioms HaltingLCS.NativeRowEmitter.comparisonWordCost
#print axioms HaltingLCS.NativeRowEmitter.emitWords_polytime
#print axioms HaltingLCS.NativeRowEmitter.explicit_final_emitter_polytime
