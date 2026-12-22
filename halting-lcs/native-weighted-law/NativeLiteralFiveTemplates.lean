import NativeBasisParametricFive
import NativeRelationSamples
import NativeCoefficientProductCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

set_option maxHeartbeats 350000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSimpArgs false

/-! Native explicit occurrence lists for all five literal families.
The finite root/group patterns are fixed constants; coefficient arrays
are the input-dependent part. Rational masses remain per occurrence. -/

namespace HaltingLCS.NativeLiteralFiveEmission

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeCoefficientProduct HaltingLCS.NativeRelationSamples
open HaltingLCS.NativeWindowEnumeration (product_polytime)
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendTable

attribute [local irreducible] words rows productVector samples

abbrev Pair := ℕ × ℕ
abbrev MatrixBits := List (List Bool)
abbrev TableLetter := (Pair ⊕ MatrixBits) × Bool
abbrev TableProto := List TableLetter
abbrev CommProto := Pair × Pair
abbrev MulProto := ℕ × ℕ × ℕ
abbrev PermProto := MatrixBits × Pair × Pair
abbrev Letter := WireName × Bool
abbrev WireWord := List Letter
abbrev WeightedWord := WireWord × ℕ × ℕ

def encRoot : (ℕ × ℕ × Row) ↪ List Bool := encPair encNat (encPair encNat encBits)
def encMatrix : MatrixBits ↪ List Bool := encList encBits
def encName : WireName ↪ List Bool := encSum encRoot encMatrix
def encLetter : Letter ↪ List Bool := encPair encName encBool
def encWord : WireWord ↪ List Bool := encList encLetter
def encWeightedWord : WeightedWord ↪ List Bool := encPair encWord (encPair encNat encNat)

structure Layout where
  tables : List TableProto
  comm : List CommProto
  mul : List MulProto
  perm : List PermProto

noncomputable def fixedList (A : Type) [Fintype A] : List A :=
  List.ofFn (Fintype.equivFin A).symm

theorem mem_fixedList {A : Type} [Fintype A] (a : A) : a ∈ fixedList A :=
  List.mem_ofFn.mpr ⟨Fintype.equivFin _ a, Equiv.symm_apply_apply _ _⟩

noncomputable def tableProto {r : ℕ} : TablePattern r → TableProto
  | .inl (g,h) => [(.inr (tableWire r g),false), (.inr (tableWire r h),false),
    (.inr (tableWire r (g*h)),true)]
  | .inr p => [(.inr (tableWire r (Matrix.SpecialLinearGroup.transvection p.property 1)),false),
    (.inl (p.val.1.val,p.val.2.val),true)]

noncomputable def commProto {r : ℕ} {hr : 4 < r} (q : Compat r hr) : CommProto :=
  ((indexWire r q.val.1.val.1, indexWire r q.val.1.val.2),
    (indexWire r q.val.2.val.1, indexWire r q.val.2.val.2))

noncomputable def mulProto {r : ℕ} {hr : 4 < r} (q : Chain r hr) : MulProto :=
  (indexWire r q.val.1, indexWire r q.val.2.1, indexWire r q.val.2.2)

noncomputable def permProto {r : ℕ} {hr : 4 < r}
    (x : Permutations r × Root r hr) : PermProto :=
  (tableWire r (permTable r x.1),
    (indexWire r x.2.val.1, indexWire r x.2.val.2),
    (indexWire r (indexPerm r x.1 x.2.val.1), indexWire r (indexPerm r x.1 x.2.val.2)))

noncomputable def layout (r : ℕ) (hr : 4 < r) : Layout :=
  ⟨(fixedList (TablePattern r)).map tableProto, (fixedList (Compat r hr)).map commProto,
    (fixedList (Chain r hr)).map mulProto, (fixedList (Permutations r × Root r hr)).map permProto⟩

def manuscriptRank : ℕ := 10^12
theorem manuscriptRank_gt : 4 < manuscriptRank := by decide

/-- The marker is a different root from the sampled relation root `(0,1)`. -/
def markerPair : Pair := (0, manuscriptRank + 6)

noncomputable def manuscriptLayout : Layout := layout manuscriptRank manuscriptRank_gt

def root (p : Pair) (a : Row) (neg : Bool) : Letter := (.inl (p.1, p.2, a), neg)
def binary (g : MatrixBits) (neg : Bool) : Letter := (.inr g, neg)

theorem root_polytime {A : Type} {enc : A ↪ List Bool} {a : A → Row}
    (ha : ComputableInPolyTime a enc encBits) (p : Pair) (s : Bool) :
    ComputableInPolyTime (fun x => root p (a x) s) enc encLetter :=
  ((sumInl encRoot encMatrix).comp ((const p.1).prod ((const p.2).prod ha))).prod (const s)

def pad (n : ℕ) (a : Row) : Row := repack (words 16 n) (chosen (words 8 n) a)

theorem pad_polytime :
    ComputableInPolyTime (fun p : ℕ × Row => pad p.1 p.2) (encPair encUnary encBits) encBits := by
  have hn := fst encUnary encBits
  have ha := snd encUnary encBits
  exact repack_polytime.comp (((words_polytime 16).comp hn).prod
    ((chosen_polytime NativeWordArrays.encWord).comp (((words_polytime 8).comp hn).prod ha)))

def one16 (n : ℕ) : Row := repack (words 16 n) [[]]

theorem one16_polytime : ComputableInPolyTime one16 encUnary encBits :=
  repack_polytime.comp ((words_polytime 16).prod (const [[]]))

def literalTableLetter (n : ℕ) (a : TableLetter) : Letter :=
  match a.1 with
  | .inl p => root p (one16 n) a.2
  | .inr g => binary g a.2

theorem tableLetter_polytime (a : TableLetter) :
    ComputableInPolyTime (fun n => literalTableLetter n a) encUnary encLetter := by
  rcases a with ⟨p | g,s⟩
  · exact root_polytime one16_polytime p s
  · exact const (binary g s)

def literalComm (p : CommProto) (a b : Row) : WireWord :=
  [root p.1 a false, root p.2 b false, root p.1 a true, root p.2 b true]

theorem literalComm_polytime (p : CommProto) :
    ComputableInPolyTime (fun q : Row × Row => literalComm p q.1 q.2)
      (encPair encBits encBits) (encList encLetter) := by
  have ha := fst encBits encBits
  have hb := snd encBits encBits
  exact (root_polytime ha p.1 false).cons' ((root_polytime hb p.2 false).cons'
    ((root_polytime ha p.1 true).cons' ((root_polytime hb p.2 true).cons' (const []))))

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

end HaltingLCS.NativeLiteralFiveEmission

#print axioms HaltingLCS.NativeLiteralFiveEmission.literalMul_polytime
#print axioms HaltingLCS.NativeLiteralFiveEmission.literalPerm_polytime
