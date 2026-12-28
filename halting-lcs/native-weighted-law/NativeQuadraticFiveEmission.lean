import NativeQuadraticFiveTemplates
import NativeQuadraticWire

set_option maxHeartbeats 380000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeQuadraticFiveEmission

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeWordArrays (words words_polytime arrayEnc)
open HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeCoefficientProduct (ProductInput encProduct)
open HaltingLCS.NativeRelationSamples
open HaltingLCS.NativeQuadraticWire
open HaltingLCS.NativeLiteralFiveEmission (Layout Pair TableLetter Letter WireWord WeightedWord
  encWord encWeightedWord encLetter root root_polytime literalComm literalComm_polytime layout fixedList manuscriptLayout)
open HaltingLCS.NativeWindowEnumeration (product_polytime)
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendTable

attribute [local irreducible] words rows productVector samples manuscriptLayout
  literalComm literalMul literalPerm literalTableLetter root pad WangPatchCompiler.product

abbrev Bundle := ℕ × List Row × List Row × List Row
def encRows : List Row ↪ List Bool := encList encBits
def encBundle : Bundle ↪ List Bool :=
  encPair encUnary (encPair encRows (encPair encRows encRows))

def relBranch (q : Bundle) : List WireWord :=
  q.2.1.map (fun a => [root (0,1) (pad q.1 a) false])

def tableBranch (L : Layout) (q : Bundle) : List WireWord :=
  L.tables.map (fun a => a.map (literalTableLetter q.1))

def commBranch (L : Layout) (q : Bundle) : List WireWord :=
  let z := WangPatchCompiler.product q.2.2.2 q.2.2.2
  L.comm.flatMap (fun p => z.map (fun pair => literalComm p pair.1 pair.2))

def mulBranch (L : Layout) (q : Bundle) : List WireWord :=
  let z := WangPatchCompiler.product q.2.2.1 q.2.2.1
  L.mul.flatMap (fun p => z.map (fun pair => literalMul p q.1 pair.1 pair.2))

def permBranch (L : Layout) (q : Bundle) : List WireWord :=
  L.perm.flatMap (fun p => q.2.2.1.map (literalPerm p q.1))

theorem relBranch_polytime :
    ComputableInPolyTime relBranch encBundle (encList encWord) := by
  have ha : ComputableInPolyTime (fun q : Bundle => q.2.1) encBundle encRows :=
    (snd encUnary (encPair encRows (encPair encRows encRows))).fst'
  have hpair : ComputableInPolyTime (fun q : Bundle × Row => (q.1.1,q.2))
      (encPair encBundle encBits) (encPair encUnary encBits) :=
    ((fst encBundle encBits).fst').prod (snd encBundle encBits)
  have hpad : ComputableInPolyTime (fun q : Bundle × Row => pad q.1.1 q.2)
      (encPair encBundle encBits) encBits := pad_polytime.comp hpair
  have hw : ComputableInPolyTime (fun q : Bundle × Row => [root (0,1) (pad q.1.1 q.2) false])
      (encPair encBundle encBits) (encList encLetter) :=
    (root_polytime hpad (0,1) false).cons' (const [])
  exact mapWithInput ha hw

theorem tableBranch_polytime (L : Layout) :
    ComputableInPolyTime (tableBranch L) encBundle (encList encWord) := by
  unfold tableBranch
  apply mapConst L.tables
  intro w _
  apply mapConst w
  intro a _
  exact (tableLetter_polytime a).comp (fst encUnary (encPair encRows (encPair encRows encRows)))

theorem commBranch_polytime (L : Layout) :
    ComputableInPolyTime (commBranch L) encBundle (encList encWord) := by
  unfold commBranch
  have h : ComputableInPolyTime (fun q : Bundle => q.2.2.2) encBundle encRows :=
    (snd encUnary (encPair encRows (encPair encRows encRows))).snd'.snd'
  have hz : ComputableInPolyTime (fun q : Bundle => WangPatchCompiler.product q.2.2.2 q.2.2.2)
      encBundle (encList (encPair encBits encBits)) := product_polytime h h
  refine flatMapConst L.comm (f := fun (q : Bundle) p =>
    (WangPatchCompiler.product q.2.2.2 q.2.2.2).map (fun z => literalComm p z.1 z.2)) ?_
  intro p _
  exact (map (literalComm_polytime p)).comp hz

theorem mulBranch_polytime (L : Layout) :
    ComputableInPolyTime (mulBranch L) encBundle (encList encWord) := by
  unfold mulBranch
  have h : ComputableInPolyTime (fun q : Bundle => q.2.2.1) encBundle encRows :=
    (snd encUnary (encPair encRows (encPair encRows encRows))).snd'.fst'
  let es : (Row × Row) ↪ List Bool := encPair encBits encBits
  have hz : ComputableInPolyTime (fun q : Bundle => WangPatchCompiler.product q.2.2.1 q.2.2.1)
      encBundle (encList es) := product_polytime h h
  have hproj : ComputableInPolyTime (fun q : Bundle × (Row × Row) => (q.1.1,q.2))
      (encPair encBundle es) encProduct :=
    ((fst encBundle es).fst').prod (snd encBundle es)
  refine flatMapConst L.mul (f := fun (q : Bundle) p =>
    (WangPatchCompiler.product q.2.2.1 q.2.2.1).map (fun z => literalMul p q.1 z.1 z.2)) ?_
  intro p _
  have hw : ComputableInPolyTime (fun q : Bundle × (Row × Row) => literalMul p q.1.1 q.2.1 q.2.2)
      (encPair encBundle es) (encList encLetter) := (literalMul_polytime p).comp hproj
  exact mapWithInput hz hw

theorem permBranch_polytime (L : Layout) :
    ComputableInPolyTime (permBranch L) encBundle (encList encWord) := by
  unfold permBranch
  apply flatMapConst L.perm
  intro p _
  let h := (snd encUnary (encPair encRows (encPair encRows encRows))).snd'.fst'
  exact mapWithInput h
    ((literalPerm_polytime p).comp ((fst encBundle encBits).fst'.prod (snd encBundle encBits)))

def weighted (ws : List WireWord) : List WeightedWord :=
  ws.map (fun w => (w, 1, 5 * ws.length))

theorem weighted_polytime :
    ComputableInPolyTime weighted (encList encWord) (encList encWeightedWord) := by
  let e := encList encWord
  let h := unary_to_binary.comp (length_list encWord)
  have hm : ComputableInPolyTime (fun p : List WireWord × WireWord => (p.2, 1, 5*p.1.length))
      (encPair e encWord) encWeightedWord :=
    (snd e encWord).prod ((const 1).prod (binary_mul' (const 5) (h.comp (fst e encWord))))
  exact mapWithInput id' hm

def emitFive (L : Layout) (q : Bundle) : List WeightedWord :=
  weighted (relBranch q) ++ weighted (tableBranch L q) ++ weighted (commBranch L q) ++
    weighted (mulBranch L q) ++ weighted (permBranch L q)

theorem emitFive_polytime (L : Layout) :
    ComputableInPolyTime (emitFive L) encBundle (encList encWeightedWord) := by
  have h₁ := weighted_polytime.comp relBranch_polytime
  have h₂ := weighted_polytime.comp (tableBranch_polytime L)
  have h₃ := weighted_polytime.comp (commBranch_polytime L)
  have h₄ := weighted_polytime.comp (mulBranch_polytime L)
  have h₅ := weighted_polytime.comp (permBranch_polytime L)
  unfold emitFive
  exact listAppend' (listAppend' (listAppend' (listAppend' h₁ h₂) h₃) h₄) h₅

theorem manuscriptEmission_polytime :
    ComputableInPolyTime (emitFive manuscriptLayout) encBundle (encList encWeightedWord) :=
  emitFive_polytime manuscriptLayout

theorem weighted_support (ws : List WireWord) (a : WeightedWord) :
    a ∈ weighted ws ↔ ∃ w ∈ ws, a = (w, 1, 5*ws.length) := by
  simp only [weighted, List.mem_map]
  exact exists_congr (fun w => and_congr_right (fun _ => eq_comm))

private theorem productLength {A B : Type} (a : List A) (b : List B) :
    (WangPatchCompiler.product a b).length = a.length * b.length := by
  simp only [WangPatchCompiler.product, List.length_flatMap, List.length_map,
    List.map_const', List.sum_replicate_nat]

theorem branchCounts (L : Layout) (q : Bundle) :
    (relBranch q).length = q.2.1.length ∧
    (tableBranch L q).length = L.tables.length ∧
    (commBranch L q).length = L.comm.length * q.2.2.2.length^2 ∧
    (mulBranch L q).length = L.mul.length * q.2.2.1.length^2 ∧
    (permBranch L q).length = L.perm.length * q.2.2.1.length := by
  simp only [relBranch, tableBranch, commBranch, mulBranch, permBranch,
    List.length_flatMap, List.length_map, productLength, List.map_const',
    List.sum_replicate_nat, pow_two, and_self]

theorem patternCounts (r : ℕ) (hr : 4 < r) :
    (layout r hr).tables.length = Fintype.card (TablePattern r) ∧
    (layout r hr).comm.length = Fintype.card (Compat r hr) ∧
    (layout r hr).mul.length = Fintype.card (Chain r hr) ∧
    (layout r hr).perm.length = Fintype.card (Permutations r × Root r hr) := by
  simp only [layout, fixedList, List.length_map, List.length_ofFn, and_self]

theorem toList_polytime {A : Type} (e : A ↪ List Bool) :
    ComputableInPolyTime Array.toList (arrayEnc e) (encList e) :=
  of_eq fun _ => rfl

abbrev DenseInput := ℕ × List Row
def encDenseInput : DenseInput ↪ List Bool := encPair encUnary encRows

def prepared (q : DenseInput) : Bundle :=
  (q.1, samples ((words 2 q.1).length,q.2), first q.1, (secondArray q.1).toList)

theorem prepared_polytime : ComputableInPolyTime prepared encDenseInput encBundle := by
  let hn := fst encUnary encRows
  let hr := snd encUnary encRows
  let hd := (length_list NativeWordArrays.encWord).comp ((words_polytime 2).comp hn)
  have hrel := samples_polytime.comp (hd.prod hr)
  have hone := rows_polytime.comp hd
  have htwo := (toList_polytime encBits).comp (secondArray_polytime.comp hn)
  exact hn.prod (hrel.prod (hone.prod htwo))

noncomputable def fromDense (q : DenseInput) : List WeightedWord :=
  emitFive manuscriptLayout (prepared q)

theorem fromDense_polytime :
    ComputableInPolyTime fromDense encDenseInput (encList encWeightedWord) :=
  manuscriptEmission_polytime.comp prepared_polytime

end HaltingLCS.NativeQuadraticFiveEmission

#print axioms HaltingLCS.NativeQuadraticFiveEmission.manuscriptEmission_polytime

#print axioms HaltingLCS.NativeQuadraticFiveEmission.branchCounts
#print axioms HaltingLCS.NativeQuadraticFiveEmission.patternCounts
#print axioms HaltingLCS.NativeQuadraticFiveEmission.fromDense_polytime
