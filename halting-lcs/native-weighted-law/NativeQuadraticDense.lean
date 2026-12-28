import NativeCoefficientProduct
import NativeQuadraticPrefix
import Mathlib.Data.List.GetD

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-! Native, width-bounded coefficient evaluation of prefix-token
polynomials, with actual multitape runtime. The machine stores only
degree-two coefficient vectors, and scans tokens right to left. -/

namespace HaltingLCS.NativeQuadraticDense

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeRelatorSyntax
open HaltingLCS.NativeCoefficientProduct (chosen chosen_polytime multiplyOccurrences
  multiplyOccurrences_polytime repack repack_polytime)

attribute [local irreducible] words

abbrev Stack := List Row
abbrev Arg := ℕ × Code
abbrev encStack : Stack ↪ List Bool := encList encBits
abbrev encArg : Arg ↪ List Bool := encPair encUnary encCode

def alphabetSize (m : ℕ) : ℕ := 12 + 5*m

theorem alphabetSize_polytime : ComputableInPolyTime alphabetSize encUnary encUnary :=
  unary_add' (const 12) (unary_mul' (const 5) id')

def oldNativeLabel (m : ℕ) (g : GeneratorCode) : ℕ :=
  if g.1 = 0 then 0
  else if g.1 = 1 then 1
  else if g.1 = 2 then 2 + 2*g.2.1 + g.2.2.toNat
  else if g.1 = 3 then 6 + 2*g.2.1 + g.2.2.toNat
  else if g.1 = 4 then 10 + g.2.1
  else 10 + m + g.2.1

theorem oldNativeLabel_polytime :
    ComputableInPolyTime (fun p : ℕ × GeneratorCode => oldNativeLabel p.1 p.2)
      (encPair encUnary encGen) encNat := by
  let hg := snd encUnary encGen
  let hm := unary_to_binary.comp (fst encUnary encGen)
  let ht := hg.fst'
  let hi := hg.snd'.fst'
  let hb := (of_finite Bool.toNat : ComputableInPolyTime Bool.toNat encBool encNat).comp hg.snd'.snd'
  let h2 := binary_mul' (const 2) hi
  exact ite_decide (decide_eq' ht (const 0)) (const 0) <|
    ite_decide (decide_eq' ht (const 1)) (const 1) <|
    ite_decide (decide_eq' ht (const 2)) (binary_add' (binary_add' (const 2) h2) hb) <|
    ite_decide (decide_eq' ht (const 3)) (binary_add' (binary_add' (const 6) h2) hb) <|
    ite_decide (decide_eq' ht (const 4)) (binary_add' (const 10) hi)
      (binary_add' (binary_add' (const 10) hm) hi)

def nativeLabel (m : ℕ) (g : GeneratorCode) : ℕ :=
  if g.1 = 6 then 10 + 2*m + g.2.1
  else if g.1 = 7 then 12 + 2*m + g.2.1
  else if g.1 = 8 then 12 + 3*m + 2*g.2.1 + g.2.2.toNat
  else oldNativeLabel m g

theorem nativeLabel_polytime :
    ComputableInPolyTime (fun p : ℕ × GeneratorCode => nativeLabel p.1 p.2)
      (encPair encUnary encGen) encNat := by
  let hg := snd encUnary encGen
  let hm := unary_to_binary.comp (fst encUnary encGen)
  let ht := hg.fst'
  let hi := hg.snd'.fst'
  let hb := (of_finite Bool.toNat : ComputableInPolyTime Bool.toNat encBool encNat).comp hg.snd'.snd'
  let h2 := binary_mul' (const 2) hm
  let h3 := binary_mul' (const 3) hm
  unfold nativeLabel
  exact ite_decide (decide_eq' ht (const 6))
    (binary_add' (binary_add' (const 10) h2) hi) <|
    ite_decide (decide_eq' ht (const 7))
      (binary_add' (binary_add' (const 12) h2) hi) <|
    ite_decide (decide_eq' ht (const 8))
      (binary_add' (binary_add' (binary_add' (const 12) h3) (binary_mul' (const 2) hi)) hb)
      oldNativeLabel_polytime
def monomials (m : ℕ) : List Word := words 2 (alphabetSize m)
def width (m : ℕ) : ℕ := (monomials m).length

theorem monomials_polytime : ComputableInPolyTime monomials encUnary (encList encWord) :=
  (words_polytime 2).comp alphabetSize_polytime

theorem width_polytime : ComputableInPolyTime width encUnary encUnary :=
  (length_list encWord).comp monomials_polytime

def oneRow (m : ℕ) : Row := repack (monomials m) [[]]

theorem oneRow_polytime : ComputableInPolyTime oneRow encUnary encBits :=
  repack_polytime.comp (monomials_polytime.prod (const [[]]))

def variableRow (m : ℕ) (g : GeneratorCode) : Row :=
  repack (monomials m) [[nativeLabel m g]]

theorem variableRow_polytime :
    ComputableInPolyTime (fun p : ℕ × GeneratorCode => variableRow p.1 p.2)
      (encPair encUnary encGen) encBits :=
  repack_polytime.comp ((monomials_polytime.comp (fst encUnary encGen)).prod
    ((nativeLabel_polytime.cons' (const [])).cons' (const [])))

def multiply (m : ℕ) (r s : Row) : Row :=
  repack (monomials m) (multiplyOccurrences (chosen (monomials m) r) (chosen (monomials m) s))

theorem multiply_polytime :
    ComputableInPolyTime (fun p : ℕ × Row × Row => multiply p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  have hw := monomials_polytime.comp (fst encUnary (encPair encBits encBits))
  have h := snd encUnary (encPair encBits encBits)
  exact repack_polytime.comp (hw.prod (multiplyOccurrences_polytime.comp
    (((chosen_polytime encWord).comp (hw.prod h.fst')).prod
      ((chosen_polytime encWord).comp (hw.prod h.snd')))))

def step (m : ℕ) (s : Stack) (t : Token) : Stack :=
  if t.1 = 0 then oneRow m :: s
  else if t.1 = 1 then variableRow m t.2 :: s
  else if t.1 = 2 ∨ t.1 = 3 then (s.getD 0 []).zipWith Bool.xor (s.getD 1 []) :: s.drop 2
  else if t.1 = 4 then multiply m (s.getD 0 []) (s.getD 1 []) :: s.drop 2
  else s

theorem step_polytime :
    ComputableInPolyTime (fun p : (ℕ × Stack) × Token => step p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encStack) encToken) encStack := by
  let hs := (fst (encPair encUnary encStack) encToken).snd'
  let hm := (fst (encPair encUnary encStack) encToken).fst'
  let ht := snd (encPair encUnary encStack) encToken
  let ho := ht.fst'
  let h0 := listGetDWithInput hs (const 0) []
  let h1 := listGetDWithInput hs (const 1) []
  let htail := listDropWithInput hs (const 2)
  let hadd := bitsZipWithInput Bool.xor h0 h1
  let hmul := multiply_polytime.comp (hm.prod (h0.prod h1))
  have he : ComputableInPolyTime (fun p : (ℕ × Stack) × Token => decide (p.2.1 = 2 ∨ p.2.1 = 3))
      (encPair (encPair encUnary encStack) encToken) encBool := by
    simpa only [Bool.decide_or] using bool_or' (decide_eq' ho (const 2)) (decide_eq' ho (const 3))
  exact ite_decide (decide_eq' ho (const 0)) ((oneRow_polytime.comp hm).cons' hs) <|
    ite_decide (decide_eq' ho (const 1)) ((variableRow_polytime.comp (hm.prod ht.snd')).cons' hs) <|
    ite_decide he (hadd.cons' htail) <|
    ite_decide (decide_eq' ho (const 4)) (hmul.cons' htail) hs

def WellSized (m k : ℕ) (st : Stack) : Prop :=
  st.length ≤ k ∧ ∀ r ∈ st, r.length ≤ width m

theorem step_size {m k : ℕ} {st : Stack} (h : WellSized m k st) (t : Token) :
    WellSized m (k+1) (step m st t) := by
  have hc : ∀ i : ℕ, (st.getD i []).length ≤ width m := by
    intro i
    by_cases hi : i < st.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h.2 _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      exact Nat.zero_le _
  have htail : ∀ r ∈ st.drop 2, r.length ≤ width m :=
    fun r hr => h.2 r (List.mem_of_mem_drop hr)
  have hcut : (st.drop 2).length ≤ k := (by rw [List.length_drop]; exact (Nat.sub_le _ _).trans h.1)
  have hOne : (oneRow m).length = width m := by
    simp only [oneRow, repack, List.length_map, width]
  have hGen : (variableRow m t.2).length = width m := by
    simp only [variableRow, repack, List.length_map, width]
  have hMul : (multiply m (st.getD 0 []) (st.getD 1 [])).length = width m := by
    simp only [multiply, repack, List.length_map, width]
  have hAdd : ((st.getD 0 []).zipWith Bool.xor (st.getD 1 [])).length ≤ width m :=
    (by rw [List.length_zipWith]; exact (Nat.min_le_left _ _).trans (hc 0))
  unfold step
  split_ifs
  · exact ⟨Nat.succ_le_succ h.1, fun r hr => (List.mem_cons.mp hr).elim
        (fun he => he ▸ hOne.le) (h.2 r)⟩
  · exact ⟨Nat.succ_le_succ h.1, fun r hr => (List.mem_cons.mp hr).elim
        (fun he => he ▸ hGen.le) (h.2 r)⟩
  · exact ⟨Nat.succ_le_succ hcut, fun r hr => (List.mem_cons.mp hr).elim
        (fun he => he ▸ hAdd) (htail r)⟩
  · exact ⟨Nat.succ_le_succ hcut, fun r hr => (List.mem_cons.mp hr).elim
        (fun he => he ▸ hMul.le) (htail r)⟩
  · exact ⟨h.1.trans (Nat.le_succ _), h.2⟩

def foldTokens (m : ℕ) (ts : Code) : Stack := ts.foldl (step m) []

theorem foldTokens_size (m : ℕ) (ts : Code) :
    WellSized m ts.length (foldTokens m ts) := by
  induction ts using List.reverseRecOn with
  | nil => simp [foldTokens, WellSized]
  | append_singleton ts t ih =>
    simpa only [foldTokens, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton] using step_size ih t

theorem stack_size {m k : ℕ} {st : Stack} (h : WellSized m k st) :
    (encStack st).length ≤ k * (2 * width m + 1) := by
  have aux (xs : List Row) (hh : ∀ r ∈ xs, r.length ≤ width m) :
      (encStack xs).length ≤ xs.length * (2*width m+1) := by
    rw [encStack, length_encList]
    induction xs with
    | nil => simp
    | cons a as ih =>
      have ha : 2 * (encBits a).length + 1 ≤ 2 * width m + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hh a (by simp))) 1
      have ht := ih (fun r hr => hh r (by simp [hr]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      simpa only [Nat.succ_mul] using (Nat.add_le_add ha ht).trans (by apply le_of_eq; ring)
  exact (aux st h.2).trans (Nat.mul_le_mul_right _ h.1)

theorem foldTokens_polytime :
    ComputableInPolyTime (fun p : Arg => foldTokens p.1 p.2) encArg encStack := by
  have hbound : ComputableInPolyTime (fun p : Arg => p.2.length * (2 * width p.1 + 1))
      encArg encUnary :=
    unary_mul' ((length_list encToken).comp (snd encUnary encCode))
      (unary_add' (unary_mul' (const 2) (width_polytime.comp (fst encUnary encCode))) (const 1))
  refine foldlWith (encA := encToken) (encL := encList encToken) (encB := encStack) (encP := encUnary)
    (par := Prod.fst) (list := Prod.snd) (step := step)
    (fst encUnary encCode) (snd encUnary encCode) (const []) step_polytime
    hbound.polyBounded ?_
  intro p i _
  exact (stack_size (foldTokens_size p.1 (p.2.take i))).trans
    (Nat.mul_le_mul_right _ (List.length_take_le' _ _))

def evalRow (p : Arg) : Row := (foldTokens p.1 p.2.reverse).getD 0 []

theorem evalRow_polytime : ComputableInPolyTime evalRow encArg encBits :=
  listGetDWithInput
    (foldTokens_polytime.comp ((fst encUnary encCode).prod
      ((listReverse encToken).comp (snd encUnary encCode)))) (const 0) []

attribute [local irreducible] evalRow width

abbrev DenseOutput := ℕ × List Row × Row
def encDenseOutput : DenseOutput ↪ List Bool := encPair encUnary (encPair (encList encBits) encBits)
abbrev encOutputWithTiles : (ℕ × Output) ↪ List Bool := encPair encUnary encOutput

def denseOutput (p : ℕ × Output) : DenseOutput :=
  (width p.1, p.2.1.map (fun c => evalRow (p.1, c)), evalRow (p.1, p.2.2))

theorem denseOutput_polytime :
    ComputableInPolyTime denseOutput encOutputWithTiles encDenseOutput := by
  let hm := fst encUnary encOutput
  let hs := snd encUnary encOutput
  let ep := encPair encOutputWithTiles encCode
  have hrow : ComputableInPolyTime (fun p : (ℕ × Output) × Code => evalRow (p.1.1,p.2))
      ep encBits :=
    evalRow_polytime.comp ((fst encOutputWithTiles encCode).fst'.prod
      (snd encOutputWithTiles encCode))
  have hrows : ComputableInPolyTime
      (fun p : ℕ × Output => p.2.1.map (fun c => evalRow (p.1, c)))
      encOutputWithTiles (encList encBits) :=
    mapWithInput (f := fun p c => evalRow (p.1,c)) hs.fst' hrow
  have hmarker : ComputableInPolyTime (fun p : ℕ × Output => evalRow (p.1,p.2.2))
      encOutputWithTiles encBits := evalRow_polytime.comp (hm.prod hs.snd')
  have hall : ComputableInPolyTime (fun p : ℕ × Output =>
      (width p.1, p.2.1.map (fun c => evalRow (p.1,c)), evalRow (p.1,p.2.2)))
      encOutputWithTiles (encPair encUnary (encPair (encList encBits) encBits)) :=
    (width_polytime.comp hm).prod (hrows.prod hmarker)
  exact hall

end HaltingLCS.NativeQuadraticDense

#print axioms HaltingLCS.NativeQuadraticDense.evalRow_polytime

#print axioms HaltingLCS.NativeQuadraticDense.denseOutput_polytime
