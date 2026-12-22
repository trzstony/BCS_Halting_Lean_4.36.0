import NativeOrderedEmitter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

/-! The executable sampler and verifier predicate on explicit base rows.
    All random seeds and questions are binary; internal tape scans use
    counters capped by the length of the explicit table. -/
set_option autoImplicit false
namespace HaltingLCS.NativeCorollaryVerifierCode

open Turing.MultiTapeTM ComputableInPolyTime
open NativeOrderedEmitter NativeRowEmitter NativeRowSyntax

def incidenceCount (rs : Table) : ℕ := 3 * rs.length

def seedBits (rs : Table) : ℕ := Nat.clog 2 (incidenceCount rs)

abbrev RandomInput := Table × ℕ
abbrev encRandom : RandomInput ↪ List Bool := encPair tableEncoding encNat

def incidenceIndex (p : RandomInput) : ℕ :=
  min (incidenceCount p.1) (p.2 % incidenceCount p.1)

theorem incidenceIndex_exact (p : RandomInput) (h : 0 < incidenceCount p.1) :
    incidenceIndex p = p.2 % incidenceCount p.1 :=
  min_eq_right (Nat.mod_lt _ h).le

def questions (p : RandomInput) : ℕ × ℕ :=
  let j := incidenceIndex p
  (j / 3, readVar (sortTable p.1,j))

def checkBit (rhs : Bool) (slot : ℕ) (a₀ a₁ b : Bool) : Bool :=
  decide (b = if slot = 0 then a₀ else if slot = 1 then a₁ else (a₀ ^^ a₁) ^^ rhs)

abbrev CheckInput := RandomInput × (Bool × Bool × Bool)
abbrev encCheck : CheckInput ↪ List Bool :=
  encPair encRandom (encPair encBool (encPair encBool encBool))

def accept (p : CheckInput) : Bool :=
  let j := incidenceIndex p.1
  checkBit (readRow (sortTable p.1.1) j).2.2.2 (j % 3) p.2.1 p.2.2.1 p.2.2.2

theorem incidenceCount_unary :
    ComputableInPolyTime incidenceCount tableEncoding encUnary := by
  let h := length_list rowEncoding
  convert unary_add' (unary_add' h h) h using 1
  funext rs
  unfold incidenceCount
  omega

theorem incidenceCount_binary :
    ComputableInPolyTime incidenceCount tableEncoding encNat :=
  unary_to_binary.comp incidenceCount_unary

theorem seedBits_polytime :
    ComputableInPolyTime seedBits tableEncoding encUnary :=
  binary_clog_two.comp incidenceCount_binary

theorem incidenceIndex_unary :
    ComputableInPolyTime incidenceIndex encRandom encUnary :=
  binary_min_unary' (incidenceCount_unary.comp (fst tableEncoding encNat))
    (binary_mod' (snd tableEncoding encNat)
      (incidenceCount_binary.comp (fst tableEncoding encNat)))

private theorem readRow_unary :
    ComputableInPolyTime (fun p : Table × ℕ => readRow p.1 p.2)
      (encPair tableEncoding encUnary) rowEncoding :=
  listGetDWithInput (fst tableEncoding encUnary)
    ((unary_div_const 3).comp (snd tableEncoding encUnary)) default

private theorem readVar_unary :
    ComputableInPolyTime readVar (encPair tableEncoding encUnary) encNat := by
  have h0 := (fst encNat (encPair encNat (encPair encNat encBool))).comp readRow_unary
  have hrest := (snd encNat (encPair encNat (encPair encNat encBool))).comp readRow_unary
  have h1 := (fst encNat (encPair encNat encBool)).comp hrest
  have h3 := (snd encNat (encPair encNat encBool)).comp hrest
  have h2 := (fst encNat encBool).comp h3
  have hs := unary_mod' (snd tableEncoding encUnary) (const 3)
  change ComputableInPolyTime (fun p : Table × ℕ =>
    if p.2 % 3 = 0 then (readRow p.1 p.2).1
    else if p.2 % 3 = 1 then (readRow p.1 p.2).2.1 else (readRow p.1 p.2).2.2.1) _ _
  simpa only [decide_eq_true_eq, Function.comp_def] using
    ((hs.decide_eq' (const 0)).ite h0 ((hs.decide_eq' (const 1)).ite h1 h2))

theorem questions_polytime :
    ComputableInPolyTime questions encRandom (encPair encNat encNat) :=
  (unary_to_binary.comp ((unary_div_const 3).comp incidenceIndex_unary)).prod
    (readVar_unary.comp ((sortTable_polytime.comp (fst tableEncoding encNat)).prod
      incidenceIndex_unary))

theorem accept_polytime : ComputableInPolyTime accept encCheck encBool := by
  have hR := fst encRandom (encPair encBool (encPair encBool encBool))
  have hA := snd encRandom (encPair encBool (encPair encBool encBool))
  have hi := incidenceIndex_unary.comp hR
  have ht := sortTable_polytime.comp ((fst tableEncoding encNat).comp hR)
  have hrow := readRow_unary.comp (ht.prod hi)
  have hrhs := hrow.snd'.snd'.snd'
  have ha₀ := hA.fst'
  have ha₁ := hA.snd'.fst'
  have hb := hA.snd'.snd'
  have hs := unary_mod' hi (const 3)
  have h0 := hs.decide_eq' (const 0)
  have h1 := hs.decide_eq' (const 1)
  have hx := bool_xor.comp ((bool_xor.comp (ha₀.prod ha₁)).prod hrhs)
  have hcheck := hb.decide_eq' (h0.ite ha₀ (h1.ite ha₁ hx))
  change ComputableInPolyTime (fun p : CheckInput => decide (p.2.2.2 =
    if incidenceIndex p.1 % 3 = 0 then p.2.1
    else if incidenceIndex p.1 % 3 = 1 then p.2.2.1
    else p.2.1 ^^ p.2.2.1 ^^ (readRow (sortTable p.1.1) (incidenceIndex p.1)).2.2.2)) encCheck encBool
  simpa only [decide_eq_true_eq, Function.comp_def] using hcheck

end HaltingLCS.NativeCorollaryVerifierCode

#print axioms HaltingLCS.NativeCorollaryVerifierCode.seedBits_polytime
#print axioms HaltingLCS.NativeCorollaryVerifierCode.questions_polytime
#print axioms HaltingLCS.NativeCorollaryVerifierCode.accept_polytime
