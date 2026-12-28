import NativeLiteralFiveTemplates
import NativeQuadraticWire

set_option maxHeartbeats 350000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeQuadraticFiveEmission

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeCoefficientProduct (chosen chosen_polytime repack repack_polytime ProductInput encProduct)
open HaltingLCS.NativeQuadraticWire (productVector productVector_polytime)
open HaltingLCS.NativeLiteralFiveEmission (Layout Pair TableLetter Letter WireWord CommProto MulProto PermProto
  root root_polytime binary encLetter literalComm literalComm_polytime)
attribute [local irreducible] words productVector

def pad (n : ℕ) (a : Row) : Row := repack (words 4 n) (chosen (words 2 n) a)

theorem pad_polytime :
    ComputableInPolyTime (fun p : ℕ × Row => pad p.1 p.2) (encPair encUnary encBits) encBits := by
  have hn := fst encUnary encBits
  have ha := snd encUnary encBits
  exact repack_polytime.comp (((words_polytime 4).comp hn).prod
    ((chosen_polytime NativeWordArrays.encWord).comp (((words_polytime 2).comp hn).prod ha)))

def one4 (n : ℕ) : Row := repack (words 4 n) [[]]

theorem one4_polytime : ComputableInPolyTime one4 encUnary encBits :=
  repack_polytime.comp ((words_polytime 4).prod (const [[]]))

def literalTableLetter (n : ℕ) (a : TableLetter) : Letter :=
  match a.1 with
  | .inl p => root p (one4 n) a.2
  | .inr g => binary g a.2

theorem tableLetter_polytime (a : TableLetter) :
    ComputableInPolyTime (fun n => literalTableLetter n a) encUnary encLetter := by
  rcases a with ⟨p | g,s⟩
  · exact root_polytime one4_polytime p s
  · exact const (binary g s)

def literalMul (p : MulProto) (n : ℕ) (a b : Row) : WireWord :=
  literalComm ((p.1, p.2.1),(p.2.1, p.2.2)) (pad n a) (pad n b) ++
    [root (p.1, p.2.2) (productVector (n,a,b)) true]

attribute [local irreducible] pad root literalComm

theorem literalMul_polytime (p : MulProto) :
    ComputableInPolyTime (fun q : ProductInput => literalMul p q.1 q.2.1 q.2.2)
      encProduct (encList encLetter) := by
  let P : CommProto := ((p.1, p.2.1), (p.2.1, p.2.2))
  have hn := fst encUnary (encPair encBits encBits)
  have hr := snd encUnary (encPair encBits encBits)
  have ha : ComputableInPolyTime (fun q : ProductInput => pad q.1 q.2.1) encProduct encBits :=
    pad_polytime.comp (hn.prod hr.fst')
  have hb : ComputableInPolyTime (fun q : ProductInput => pad q.1 q.2.2) encProduct encBits :=
    pad_polytime.comp (hn.prod hr.snd')
  have hpads : ComputableInPolyTime (fun q : ProductInput => (pad q.1 q.2.1, pad q.1 q.2.2))
      encProduct (encPair encBits encBits) := ha.prod hb
  have hcomm : ComputableInPolyTime
      (fun q : ProductInput => literalComm P (pad q.1 q.2.1) (pad q.1 q.2.2))
      encProduct (encList encLetter) := (literalComm_polytime P).comp hpads
  have htail : ComputableInPolyTime
      (fun q : ProductInput => [root (p.1,p.2.2) (productVector q) true])
      encProduct (encList encLetter) :=
    (root_polytime productVector_polytime (p.1,p.2.2) true).cons' (const [])
  exact listAppend' hcomm htail

def literalPerm (p : PermProto) (n : ℕ) (a : Row) : WireWord :=
  [binary p.1 false, root p.2.1 (pad n a) false, binary p.1 true, root p.2.2 (pad n a) true]

theorem literalPerm_polytime (p : PermProto) :
    ComputableInPolyTime (fun q : ℕ × Row => literalPerm p q.1 q.2)
      (encPair encUnary encBits) (encList encLetter) :=
  (const (binary p.1 false)).cons' ((root_polytime pad_polytime p.2.1 false).cons'
    ((const (binary p.1 true)).cons' ((root_polytime pad_polytime p.2.2 true).cons' (const []))))


end HaltingLCS.NativeQuadraticFiveEmission
