import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAffine
import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldLabel
import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeChunks
import Papers.LowTotalDegree.ProjectionPCPFieldBitLinePacking
import Papers.LowTotalDegree.ProjectionPCPNativeFirstTwo
import Papers.LowTotalDegree.TupleNativeBinaryModulus
import Papers.LowTotalDegree.TupleVerifierFieldSetup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Papers.LowTotalDegree.BCSHalting.CVYBitResources
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Algebra.BigOperators.Expect

/-! A native source for the exact uniform ordinary affine-line law, independent
of projection-PCP dimensions. The unary budget is a genuine output-length
charge on arbitrary inputs; on an admitted degree/dimension it enumerates
all geometric lines exactly once. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
set_option exponentiation.threshold 2048

namespace HaltingLCS.NativeCVYLines

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree
open Papers.LowTotalDegree.Tuple
open BCSHalting.LocalVerifierSampler BCSHalting.CanonicalVerifierLines
open ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeAffine
open ProjectionPCPFieldBitNativeChunks (chunks chunks_polytime chunks_flatten_ofFn)
open ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeCodec
open ProjectionPCPNativeFirstTwo
open Polynomial
open scoped BigOperators

/- The projection-PCP proof fragments below use its already checked primitive
affine evaluator, radix point packing and two-minimum machine, but no
projection-PCP-specific chosen field or ambient dimensions. -/
abbrev PairCode := ℕ × ℕ
def pairEncoding : PairCode ↪ List Bool := encPair encNat encNat

def firstPairs (xs : List PairCode) : List PairCode :=
  xs.eraseDupsBy fun a b => decide (a = b)

theorem firstPairs_polytime :
    ComputableInPolyTime firstPairs (encList pairEncoding) (encList pairEncoding) :=
  eraseDupsByWithInput id'
    (decide_eq' (fst (encPair (encList pairEncoding) pairEncoding) pairEncoding).snd'
      (snd (encPair (encList pairEncoding) pairEncoding) pairEncoding))

theorem firstPairs_nodup (xs : List PairCode) : (firstPairs xs).Nodup :=
  List.nodup_eraseDupsBy_eq _

theorem mem_firstPairs (xs : List PairCode) (p : PairCode) : p ∈ firstPairs xs ↔ p ∈ xs :=
  List.mem_eraseDupsBy_eq

def pairDifference (p : PointWords × PointWords) : PointWords :=
  (p.1.zip p.2).map nativeResidueAddition

theorem pairDifference_polytime :
    ComputableInPolyTime pairDifference (encPair pointWordsEncoding pointWordsEncoding)
      pointWordsEncoding := by
  unfold pairDifference pointWordsEncoding
  exact (ComputableInPolyTime.map (ComputableInPolyTime.bitsZipWith Bool.xor)).comp
    (ComputableInPolyTime.zip encBits encBits)
abbrev CanonicalInput := LineData × List (List Bool)

def canonicalInputEncoding : CanonicalInput ↪ List Bool :=
  encPair lineDataEncoding (encList encBits)

def labels (p : CanonicalInput) : List ℕ :=
  (affineParameters p).map nativePointCode

theorem labels_polytime : ComputableInPolyTime labels canonicalInputEncoding listNatEncoding :=
  (ComputableInPolyTime.map nativePointCode_polytime).comp affineParameters_polytime

def nativeLineCode (p : CanonicalInput) : Option (ℕ × ℕ) :=
  nativeFirstTwo (labels p)

theorem nativeLineCode_polytime :
    ComputableInPolyTime nativeLineCode canonicalInputEncoding (encOption (encPair encNat encNat)) :=
  nativeFirstTwo_polytime.comp labels_polytime

private theorem min_val_eq_of_image {a : ℕ} (xs : Finset ℕ) (s : Finset (Fin a))
    (hx : xs.Nonempty) (hs : s.Nonempty) (he : xs = s.image Fin.val) :
    xs.min' hx = (s.min' hs).val := by
  subst xs
  exact Finset.min'_image (f := fun i : Fin a => i.val) (fun _ _ h => h) s hx

theorem nativeLineCode_exact_of_labels {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {q n : ℕ} (e : F ≃ Fin q) (l : Line F n) (p : CanonicalInput)
    (hl : (labels p).toFinset = (labeledLine e l).image Fin.val) :
    nativeLineCode p = some ((first e l).val, (second e l).val) := by
  let xs := (labels p).toFinset
  have h : xs.Nonempty := by
    change (labels p).toFinset.Nonempty
    rw [hl]
    exact (labeledLine_nonempty e l).image _
  have h₁ : xs.min' h = (first e l).val :=
    min_val_eq_of_image _ _ h (labeledLine_nonempty e l) hl
  have hr : xs.erase (xs.min' h) = ((labeledLine e l).erase (first e l)).image Fin.val := by
    rw [h₁, show xs = _ from hl, Finset.image_erase Fin.val_injective]
  have h' : (xs.erase (xs.min' h)).Nonempty := hr.symm ▸ (rest_nonempty e l).image _
  have h₂ : (xs.erase (xs.min' h)).min' h' = (second e l).val :=
    min_val_eq_of_image _ _ h' (rest_nonempty e l) hr
  exact (nativeFirstTwo_exact (labels p) h h').trans
    (congrArg some (congrArg₂ Prod.mk h₁ h₂))

local notation "Bit" => ZMod 2

noncomputable section Labels

variable {k d : ℕ} (m : Vector Bit (k + 1))
  [Fact (Irreducible (Modulus m))] (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k)
  (hLead : m.get (Fin.last k) = 1)

def linePacket (a b : Fin d → (AdjoinRoot (Modulus m))) : LineData :=
  (residueBoolWord m, List.ofFn (fun i => residueBoolWord (residueEncode m hm hd (a i))),
    List.ofFn (fun i => residueBoolWord (residueEncode m hm hd (b i))))

include hLead in
theorem affineCode_exact (a b : Fin d → (AdjoinRoot (Modulus m))) (t : Vector Bit k) :
    nativePointCode (affineParameter (linePacket m hm hd a b, residueBoolWord t)) =
      (pointLabel (fieldLabel m hm hd) (a + residueDecode m t • b)).val := by
  have hdeg : (Modulus m).degree = (k : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
  unfold linePacket
  rw [affineParameter_exact]
  have he (i : Fin d) : residueAffine m t (residueEncode m hm hd (a i))
      (residueEncode m hm hd (b i)) = residueEncode m hm hd ((a + residueDecode m t • b) i) := by
    apply (Function.LeftInverse.injective (residueEncode_decode m hm hd))
    rw [residueAffine_decode m _ _ _ hLead hm hdeg,
      residueDecode_encode, residueDecode_encode, residueDecode_encode]
    rfl
  simp only [he]
  exact nativePointCode_exact (fieldLabel m hm hd)
    (fun x => residueBoolWord (residueEncode m hm hd x)) (fun _ => by simp [residueBoolWord])
    (fieldLabel_exact m hm hd) _

variable [Fintype (AdjoinRoot (Modulus m))] [DecidableEq (AdjoinRoot (Modulus m))]

include hLead in
theorem labels_exact (a b : Fin d → AdjoinRoot (Modulus m))
    (l : Line (AdjoinRoot (Modulus m)) d)
    (hl : l.val = EndToEnd.line a b) :
    (labels (linePacket m hm hd a b, (binaryTailVectors k).map residueBoolWord)).toFinset =
      (labeledLine (fieldLabel m hm hd) l).image Fin.val := by
  have he :
      labels (linePacket m hm hd a b, (binaryTailVectors k).map residueBoolWord) =
        (binaryTailVectors k).map
          (fun t => (pointLabel (fieldLabel m hm hd) (a + residueDecode m t • b)).val) := by
    simp only [labels, affineParameters, List.map_map]
    apply List.map_congr_left
    intro t _
    exact affineCode_exact m hm hd hLead a b t
  rw [he]
  ext j
  simp only [List.mem_toFinset, List.mem_map, labeledLine, Finset.mem_image, Finset.mem_map, hl]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨_, ⟨_, EndToEnd.mem_line.mpr ⟨_, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := EndToEnd.mem_line.mp hz
    refine ⟨residueEncode m hm hd t, binaryTailVectors_complete _ _, ?_⟩
    rw [residueDecode_encode, ht]
    rfl

end Labels

theorem flatten_len {k d : ℕ} (a : Fin d → List Bool) (h : ∀ i, (a i).length = k) :
    (List.ofFn a).flatten.length = k * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, h, ih _ (fun i => h i.succ),
      Nat.mul_succ, Nat.add_comm]

theorem typed_word {k : ℕ} (w : List Bool) (h : w.length = k) :
    ∃ v : Vector (ZMod 2) k, residueBoolWord v = w := by
  let v : Vector (ZMod 2) k := Vector.ofFn
    (fun i => if w[i.val]'(h ▸ i.isLt) then 1 else 0)
  refine ⟨v, List.ext_getElem (by simp [residueBoolWord, h]) ?_⟩
  intro j hj hj'
  simp only [residueBoolWord, List.getElem_ofFn]
  have hV : v.get ⟨j, h ▸ hj'⟩ = if w[j] then 1 else 0 :=
    Vector.getElem_ofFn _
  rw [hV]
  cases w[j] <;> decide

theorem chunk_length_of_lt {k d j : ℕ} {w : List Bool}
    (hw : w.length = k * d) (hj : j < d) :
    (ProjectionPCPFieldBitNativeChunks.chunk (((k, d), w), j)).length = k := by
  have hle : k * (j + 1) ≤ k * d := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at hle
  simp only [ProjectionPCPFieldBitNativeChunks.chunk, List.length_take, List.length_drop, hw]
  exact min_eq_left (by omega)

section PairGeometry

variable {k d : ℕ} (m : Vector Bit (k + 1))
variable (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k)

noncomputable def encodePoint (a : Fin d → AdjoinRoot (Modulus m)) : PointWords :=
  List.ofFn (fun i => residueBoolWord (residueEncode m hm hd (a i)))

theorem encodePoint_injective : Function.Injective (encodePoint (d := d) m hm hd) := by
  intro a b h
  funext i
  have hc := congrFun (List.ofFn_injective h) i
  have ht := residueBoolWord_injective k hc
  simpa only [residueDecode_encode] using congrArg (residueDecode m) ht

theorem pointDifference_exact (a b : Fin d → AdjoinRoot (Modulus m)) :
    pairDifference (encodePoint m hm hd a, encodePoint m hm hd b) =
      encodePoint m hm hd (a - b) := by
  apply List.ext_getElem (by simp [pairDifference,encodePoint])
  intro j hj hj'
  simp only [pairDifference,encodePoint,List.getElem_map,List.getElem_zip,List.getElem_ofFn]
  let x := residueEncode m hm hd (a ⟨j,by simpa [encodePoint] using hj'⟩)
  let y := residueEncode m hm hd (b ⟨j,by simpa [encodePoint] using hj'⟩)
  rw [nativeResidueAddition_exact]
  apply congrArg residueBoolWord
  apply (Function.LeftInverse.injective (residueEncode_decode m hm hd))
  have hneg : residueNeg y = y := by
    apply Vector.ext
    intro i hi
    simp [residueNeg,ZMod.neg_eq_self_mod_two,y]
    rfl
  have hsem : residueDecode m (residueAdd x y) = residueDecode m x - residueDecode m y := by
    rw [residueAdd_decode, sub_eq_add_neg, ← residueNeg_decode, hneg]
  change residueDecode m (residueAdd x y) = _
  rw [hsem]
  simp [x,y,residueDecode_encode]

noncomputable section Lines

variable [Fact (Irreducible (Modulus m))]
  [Fintype (AdjoinRoot (Modulus m))] [DecidableEq (AdjoinRoot (Modulus m))]

def lineOfPair (a b : Fin d → AdjoinRoot (Modulus m)) (hab : a ≠ b) :
    Line (AdjoinRoot (Modulus m)) d :=
  ⟨EndToEnd.line a (b - a), EndToEnd.mem_lines.mpr ⟨a, b - a, sub_ne_zero.mpr hab.symm, rfl⟩⟩

def canonicalPair (l : Line (AdjoinRoot (Modulus m)) d) : PairCode :=
  ((first (fieldLabel m hm hd) l).val, (second (fieldLabel m hm hd) l).val)

end Lines

end PairGeometry


abbrev Blocks := List (List Bool)
abbrev Payload := (List Bool × Blocks) × List PointWords
abbrev Profile := (ℕ × (ℕ × ℕ)) × List Bool
def encScalarList : Blocks ↪ List Bool := encList encBits
def encPointList : List PointWords ↪ List Bool := encList pointWordsEncoding
def encPayload : Payload ↪ List Bool := encPair (encPair encBits encScalarList) encPointList
def encProfile : Profile ↪ List Bool := encPair (encPair encUnary (encPair encUnary encUnary)) encBits

def scalars (p : Profile) : Blocks := nativeBoundedEnumeration (p.1.1,p.1.2.1)

def ambient (p : Profile) : List PointWords :=
  (nativeBoundedEnumeration (p.1.1,p.1.2.1 * p.1.2.2)).map
    (fun w => chunks ((p.1.2.1,p.1.2.2),w))

def payload (p : Profile) : Payload := ((p.2,scalars p),ambient p)

theorem payload_polytime : ComputableInPolyTime payload encProfile encPayload := by
  have h : ComputableInPolyTime (id : Profile → Profile) encProfile encProfile := id'
  have hb := h.fst'.fst'
  have hk := h.fst'.snd'.fst'
  have hd := h.fst'.snd'.snd'
  have hs : ComputableInPolyTime scalars encProfile encScalarList :=
    nativeBoundedEnumeration_polytime.comp (hb.prod hk)
  have hr := nativeBoundedEnumeration_polytime.comp (hb.prod (unary_mul' hk hd))
  have hi := fst encProfile encBits
  have hz := snd encProfile encBits
  have ha : ComputableInPolyTime ambient encProfile encPointList :=
    mapWithInput hr (chunks_polytime.comp (((hk.prod hd).comp hi).prod hz))
  exact (h.snd'.prod hs).prod ha

abbrev PairInput := (Payload × PointWords) × PointWords
def encPairInput : PairInput ↪ List Bool :=
  encPair (encPair encPayload pointWordsEncoding) pointWordsEncoding

def pairData (u : PairInput) : CanonicalInput :=
  ((u.1.1.1.1,u.1.2,pairDifference (u.2,u.1.2)),u.1.1.1.2)

def pairLine (u : PairInput) : Option PairCode :=
  if u.1.2 == u.2 then none else nativeLineCode (pairData u)

private theorem pairLine_polytime :
    ComputableInPolyTime pairLine encPairInput (encOption pairEncoding) := by
  have hh : ComputableInPolyTime (id : PairInput → PairInput) encPairInput encPairInput := id'
  have ha := hh.fst'.snd'
  have hb := hh.snd'
  have hd := pairDifference_polytime.comp (hb.prod ha)
  have hm := hh.fst'.fst'.fst'.fst'
  have hf := hh.fst'.fst'.fst'.snd'
  have h : ComputableInPolyTime pairData encPairInput canonicalInputEncoding :=
    (hm.prod (ha.prod hd)).prod hf
  exact (ha.beq hb).ite (const none) (nativeLineCode_polytime.comp h)

private theorem optionToList_polytime {A : Type} (e : A ↪ List Bool) :
    ComputableInPolyTime Option.toList (encOption e) (encList e) := by
  have hs := snd (encOption e) e
  have h : ComputableInPolyTime (fun p : Option A × A => [p.2])
      (encPair (encOption e) e) (encList e) :=
    (cons e).comp (hs.prod (const []))
  have hC : ComputableInPolyTime (fun q : Option A => q.elim [] (fun c => [c]))
      (encOption e) (encList e) :=
    optionElimWithInput (value := id) (body := fun _ c => [c]) id' (const []) h
  exact hC.of_enc_eq (fun p => by cases p <;> rfl)

def candidatesAt (p : Payload × PointWords) : List PairCode :=
  p.1.2.flatMap fun b => (pairLine (p,b)).toList

def candidates (p : Payload) : List PairCode :=
  p.2.flatMap fun a => candidatesAt (p,a)

def ordinaryLines (p : Profile) : List PairCode := firstPairs (candidates (payload p))

theorem ordinaryLines_polytime :
    ComputableInPolyTime ordinaryLines encProfile (encList pairEncoding) := by
  have hAt : ComputableInPolyTime candidatesAt (encPair encPayload pointWordsEncoding)
      (encList pairEncoding) :=
    flatMapWithInput (fst encPayload pointWordsEncoding).snd'
      ((optionToList_polytime pairEncoding).comp pairLine_polytime)
  have hAll : ComputableInPolyTime candidates encPayload (encList pairEncoding) :=
    flatMapWithInput (snd (encPair encBits encScalarList) encPointList) hAt
  exact firstPairs_polytime.comp (hAll.comp payload_polytime)

theorem ordinaryLines_nodup (p : Profile) : (ordinaryLines p).Nodup := firstPairs_nodup _

noncomputable section Exact

variable {k d : ℕ} (M : Vector (ZMod 2) (k + 1))
variable (hm : (Modulus M).Monic) (hd : (Modulus M).natDegree = k)
variable (budget : ℕ)

local notation "input" => ((budget,k,d),residueBoolWord M)
local notation "F₀" => AdjoinRoot (Modulus M)

theorem scalarPackets_exact
    (hb : 2 ^ k ≤ nativeLayoutFieldBudget budget) :
    scalars input = (binaryTailVectors k).map residueBoolWord := by
  unfold scalars
  rw [nativeBoundedEnumeration_exact hb, chargedBinaryTails_exact]

theorem ambient_exact
    (hb : 2 ^ (k * d) ≤ nativeLayoutFieldBudget budget) (z : PointWords) :
    z ∈ ambient input ↔ ∃ a : Fin d → F₀, encodePoint M hm hd a = z := by
  unfold ambient
  rw [nativeBoundedEnumeration_exact hb, chargedBinaryTails_exact]
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    have hl : (residueBoolWord v).length = k * d := by simp [residueBoolWord]
    have hv (i : Fin d) : ∃ c : Vector (ZMod 2) k, residueBoolWord c =
        ProjectionPCPFieldBitNativeChunks.chunk (((k,d),residueBoolWord v),i.val) :=
      typed_word _ (chunk_length_of_lt hl i.isLt)
    refine ⟨fun i => residueDecode M (hv i).choose, ?_⟩
    apply List.ext_getElem (by simp [encodePoint, ProjectionPCPFieldBitNativeChunks.chunks])
    intro j hj hj'
    simp only [encodePoint, List.getElem_ofFn, residueEncode_decode,
      ProjectionPCPFieldBitNativeChunks.chunks, List.getElem_map, List.getElem_range]
    exact (hv ⟨j, by simpa [encodePoint] using hj⟩).choose_spec
  · rintro ⟨a,rfl⟩
    let f (i : Fin d) := residueBoolWord (residueEncode M hm hd (a i))
    have hlen (i : Fin d) : (f i).length = k := by simp [f,residueBoolWord]
    obtain ⟨v,hv⟩ := typed_word (List.ofFn f).flatten (flatten_len f hlen)
    apply List.mem_map.mpr
    refine ⟨(List.ofFn f).flatten, ?_, chunks_flatten_ofFn f hlen⟩
    exact List.mem_map.mpr ⟨v,binaryTailVectors_complete _ v,hv⟩

variable [Fact (Irreducible (Modulus M))] [Fintype (AdjoinRoot (Modulus M))]
variable [DecidableEq (AdjoinRoot (Modulus M))]
variable (hLead : M.get (Fin.last k) = 1)
variable (hbS : 2 ^ k ≤ nativeLayoutFieldBudget budget)
variable (hbA : 2 ^ (k * d) ≤ nativeLayoutFieldBudget budget)

include hLead hbS in
private theorem pairLine_exact {a b : Fin d → F₀} (hab : a ≠ b) :
    pairLine ((payload input,encodePoint M hm hd a),encodePoint M hm hd b) =
      some (canonicalPair M hm hd (lineOfPair M a b hab)) := by
  have he : encodePoint M hm hd a ≠ encodePoint M hm hd b :=
    fun h => hab (encodePoint_injective M hm hd h)
  unfold pairLine
  simp only [beq_eq_false_iff_ne.mpr he,Bool.false_eq_true,ite_false]
  unfold pairData payload
  dsimp only
  rw [pointDifference_exact, scalarPackets_exact M budget hbS]
  exact nativeLineCode_exact_of_labels (fieldLabel M hm hd) _ _
    (labels_exact M hm hd hLead a (b-a) (lineOfPair M a b hab) rfl)

include hLead hbS hbA

theorem ordinaryLines_mem (c : PairCode) :
    c ∈ ordinaryLines input ↔ ∃ l : Line F₀ d, canonicalPair M hm hd l = c := by
  simp only [ordinaryLines, mem_firstPairs, candidates, candidatesAt, List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,b,hb,hc⟩
    obtain ⟨a,rfl⟩ := (ambient_exact M hm hd budget hbA a).mp ha
    obtain ⟨b,rfl⟩ := (ambient_exact M hm hd budget hbA b).mp hb
    by_cases hab : a = b
    · subst b
      simp [pairLine] at hc
    · rw [pairLine_exact M hm hd budget hLead hbS hab] at hc
      exact ⟨lineOfPair M a b hab, (List.mem_singleton.mp hc).symm⟩
  · rintro ⟨l,rfl⟩
    let a := BCSHalting.LocalVerifierSampler.base l
    let v := direction l
    have hV : v ≠ 0 := direction_ne_zero l
    have hAB : a ≠ a + v := fun h => hV
      (add_left_cancel (show a + v = a + 0 by simpa using h.symm))
    have hL : lineOfPair M a (a+v) hAB = l := by
      apply Subtype.ext
      change EndToEnd.line a ((a+v)-a) = l.val
      rw [add_sub_cancel_left]
      exact BCSHalting.LocalVerifierSampler.line_eq l
    refine ⟨encodePoint M hm hd a, (ambient_exact M hm hd budget hbA _).mpr ⟨a,rfl⟩,
      encodePoint M hm hd (a+v), (ambient_exact M hm hd budget hbA _).mpr ⟨a+v,rfl⟩, ?_⟩
    rw [pairLine_exact M hm hd budget hLead hbS hAB, hL]
    simp

def ordinaryLineEquiv :
    Fin (ordinaryLines input).length ≃ Line F₀ d :=
  (List.Nodup.getEquiv _ (ordinaryLines_nodup input)).trans
    (Equiv.ofBijective
      (fun l : Line F₀ d => ⟨canonicalPair M hm hd l,
        (ordinaryLines_mem M hm hd budget hLead hbS hbA _).mpr ⟨l,rfl⟩⟩)
      (by
        constructor
        · intro l l' h
          apply ProjectionPCPFieldBitLinePacking.lineCode_injective (fieldLabel M hm hd)
          have hh := congrArg Subtype.val h
          exact Prod.ext (Fin.ext (congrArg Prod.fst hh)) (Fin.ext (congrArg Prod.snd hh))
        · intro c
          obtain ⟨l,hl⟩ := (ordinaryLines_mem M hm hd budget hLead hbS hbA c.val).mp c.property
          exact ⟨l,Subtype.ext hl⟩)).symm

include hm hd in
theorem ordinaryLineDenominator :
    (ordinaryLines input).length = Fintype.card (Line F₀ d) := by
  simpa using Fintype.card_congr (ordinaryLineEquiv M hm hd budget hLead hbS hbA)

/-- This applies to every line-indexed conditional expectation in
CVY.bitDrawLaw, outer or inner, with no multiplicity weighting of directions. -/
theorem ordinaryLineUniform (f : Line F₀ d → ℝ) :
    (𝔼 i : Fin (ordinaryLines input).length,
      f (ordinaryLineEquiv M hm hd budget hLead hbS hbA i)) = (𝔼 l : Line F₀ d, f l) :=
  Fintype.expect_equiv (ordinaryLineEquiv M hm hd budget hLead hbS hbA) _ f (fun _ => rfl)

end Exact

section ManuscriptBudget
open BCSHalting.CVY

/-- The revision here uses the quadratic field requirement from the manuscript
rather than the older CVY concrete verifier's linear field threshold. -/
def manuscriptTarget (n : ℕ) : ℕ :=
  max (bitGridSide n) (8 * (bitOuterDim n + bitInnerDim n + 1) * (bitOuterTestDegree n + 1)^2)

def manuscriptFieldBits (n : ℕ) : ℕ := Nat.clog 2 (manuscriptTarget n)
def manuscriptDim (p : ℕ × Bool) : ℕ :=
  if p.2 then bitInnerDim p.1 else bitOuterDim p.1
def manuscriptBudget (n : ℕ) : ℕ := (2 * bitPaddedCount n)^792

theorem manuscriptFieldBits_le (n : ℕ) :
    manuscriptFieldBits n ≤ 3 * bitFieldExponent 3200 n := by
  let b := bitOuterTestDegree n
  let q := 2 ^ bitFieldExponent 3200 n
  have hb : bitOuterDegree n ≤ b := degree_le_bitLiftBound _
  have hm : bitOuterDim n ≤ b := by
    have hs : 1 ≤ bitGridSide n - 1 := by have := bitGridSide_ge_four n; omega
    have ht := (Nat.mul_le_mul_left (bitOuterDim n) hs).trans hb
    simpa only [mul_one] using ht
  have hs : bitInnerDim n ≤ b := by
    change bitInnerDim n ≤ bitInnerDim n * 2 ^ (bitInnerDim n - 1)
    have h := Nat.mul_le_mul_left (bitInnerDim n)
      (Nat.one_le_pow (bitInnerDim n - 1) 2 (by decide))
    simpa only [mul_one] using h
  have hq : 3200 * (b+1) ≤ q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (bitFieldTarget_le 3200 n))
  have hOne : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
  have hg : bitGridSide n ≤ q := (le_max_left _ _).trans (bitFieldTarget_le 3200 n)
  have hreq : manuscriptTarget n ≤ q ^ 3 := by
    unfold manuscriptTarget
    apply max_le
    · exact hg.trans (by simpa only [pow_one] using
        (Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 1 ≤ 3)))
    · change 8 * (bitOuterDim n + bitInnerDim n + 1) * (b+1)^2 ≤ q ^ 3
      calc
        _ ≤ 8 * (2*(b+1)) * (b+1)^2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (by omega))
        _ = 16 * (b+1)^3 := by ring
        _ ≤ (3200 * (b+1))^3 := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (by decide : 16 ≤ 3200^3)
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hq _
  apply Nat.clog_le_of_le_pow
  simpa only [q,← pow_mul,mul_comm] using hreq

theorem manuscriptDim_pos (p : ℕ × Bool) : 0 < manuscriptDim p := by
  cases h : p.2
  · simpa only [manuscriptDim,h,Bool.false_eq_true,ite_false] using bitOuterDim_pos p.1
  · simpa only [manuscriptDim,h,ite_true] using bitInnerDim_pos p.1

set_option exponentiation.threshold 2048 in
theorem manuscriptBudget_admits (p : ℕ × Bool) :
    2 ^ (manuscriptFieldBits p.1 * manuscriptDim p) ≤ nativeLayoutFieldBudget (manuscriptBudget p.1) := by
  let d := manuscriptDim p
  let e := bitFieldExponent 3200 p.1
  let h := bitGridSide p.1
  have hp : d * e ≤ 264 * h := by
    obtain ⟨hOuter,hInner⟩ := cvyBit_log_products p.1
    cases hb : p.2
    · simpa only [d,manuscriptDim,hb,Bool.false_eq_true,ite_false] using
        hOuter.trans (Nat.mul_le_mul_right _ (by decide : 33 ≤ 264))
    · simpa only [d,manuscriptDim,hb,ite_true] using
        (Nat.mul_le_mul_right e (Nat.le_succ (bitInnerDim p.1))).trans hInner
  have hw : manuscriptFieldBits p.1 * d ≤ 792 * h := by
    calc
      _ ≤ (3*e)*d := Nat.mul_le_mul_right d (manuscriptFieldBits_le p.1)
      _ = 3*(d*e) := by ring
      _ ≤ 3*(264*h) := Nat.mul_le_mul_left 3 hp
      _ = _ := by ring
  have hPow := Nat.pow_le_pow_left (cvyTwoPowGridSide_le p.1) 792
  rw [← pow_mul, mul_comm h 792] at hPow
  calc
    _ ≤ 2 ^ (792*h) := Nat.pow_le_pow_right (by decide) hw
    _ ≤ manuscriptBudget p.1 := hPow
    _ ≤ _ := by unfold nativeLayoutFieldBudget; omega

theorem manuscriptScalarBudget_admits (p : ℕ × Bool) :
    2 ^ manuscriptFieldBits p.1 ≤ nativeLayoutFieldBudget (manuscriptBudget p.1) := by
  have h := Nat.mul_le_mul_left (manuscriptFieldBits p.1) (manuscriptDim_pos p)
  change manuscriptFieldBits p.1 * 1 ≤ _ at h
  rw [mul_one] at h
  exact (Nat.pow_le_pow_right (by decide) h).trans (manuscriptBudget_admits p)


def encManuscriptInput : (ℕ × Bool) ↪ List Bool := encPair encUnary encBool

private theorem padded_polytime : ComputableInPolyTime bitPaddedCount encUnary encUnary :=
  unary_max.comp ((const 16).prod id')

private theorem gridSide_polytime : ComputableInPolyTime bitGridSide encUnary encUnary :=
  (unary_clog_const 2).comp padded_polytime

private def outerSearch (n : ℕ) : ℕ :=
  ((List.range (bitPaddedCount n + 1)).find?
    (fun i => decide (bitPaddedCount n ≤ bitGridSide n ^ i))).getD 0

private theorem outerSearch_exact (n : ℕ) : outerSearch n = bitOuterDim n := by
  have hh := bitGridSide_ge_four n
  have hbase : 1 < bitGridSide n := by omega
  have hmax : bitOuterDim n ≤ bitPaddedCount n :=
    Nat.clog_le_of_le_pow ((Nat.lt_two_pow_self (n := bitPaddedCount n)).le.trans
      (Nat.pow_le_pow_left (show 2 ≤ bitGridSide n by omega) _))
  have hhFind : ((List.range (bitPaddedCount n + 1)).find?
    (fun i => decide (bitPaddedCount n ≤ bitGridSide n ^ i))) = some (bitOuterDim n) := by
    apply List.find?_range_eq_some.mpr
    refine ⟨decide_eq_true (Nat.le_pow_clog hbase _),
      List.mem_range.mpr (Nat.lt_succ_of_le hmax),?_⟩
    intro j hj
    have hz := (Nat.lt_clog_iff_pow_lt hbase).mp hj
    have hz' : ¬ bitPaddedCount n ≤ bitGridSide n ^ j := not_le.mpr hz
    simp [hz']
  simp [outerSearch,hhFind]

private theorem outerDim_polytime : ComputableInPolyTime bitOuterDim encUnary encUnary := by
  let e := encPair encUnary encUnary
  have hPow : ComputableInPolyTime (fun p : ℕ × ℕ => bitGridSide p.1 ^ p.2) e encNat :=
    binary_pow' (unary_to_binary.comp (gridSide_polytime.comp (fst encUnary encUnary)))
      (snd encUnary encUnary)
  have hN := unary_to_binary.comp (padded_polytime.comp (fst encUnary encUnary))
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ => decide (bitPaddedCount p.1 ≤ bitGridSide p.1 ^ p.2))
      e encBool := by
    simpa only [Function.comp_def, ← decide_not, not_lt] using bool_not.comp (binary_lt' hPow hN)
  have hf : ComputableInPolyTime (fun n : ℕ => (List.range (bitPaddedCount n + 1)).find?
    (fun i => decide (bitPaddedCount n ≤ bitGridSide n ^ i))) encUnary (encOption encUnary) :=
    findWithInput (test := fun n i => decide (bitPaddedCount n ≤ bitGridSide n ^ i))
      (range.comp (unary_add' padded_polytime (const 1))) ht
  exact (optionGetDWithInput hf (const 0)).of_enc_eq (fun n => congrArg encUnary (outerSearch_exact n).symm)

private theorem outerDegree_polytime : ComputableInPolyTime bitOuterDegree encUnary encUnary :=
  unary_mul' outerDim_polytime (unary_sub' gridSide_polytime (const 1))

private theorem innerDim_polytime : ComputableInPolyTime bitInnerDim encUnary encUnary :=
  (unary_clog_const 2).comp (unary_add' outerDegree_polytime (const 1))

private theorem liftDegree_polytime : ComputableInPolyTime bitOuterTestDegree encUnary encNat :=
  binary_mul' (unary_to_binary.comp innerDim_polytime)
    (binary_two_pow.comp (unary_sub' innerDim_polytime (const 1)))

private theorem natMaximum_polytime {A : Type} {ea : A ↪ List Bool} {f g : A → ℕ}
    (hf : ComputableInPolyTime f ea encNat) (hg : ComputableInPolyTime g ea encNat) :
    ComputableInPolyTime (fun p => max (f p) (g p)) ea encNat :=
  ((binary_lt' hf hg).ite hg hf).of_enc_eq (fun p => by
    by_cases hh : f p < g p
    · simp [hh,max_eq_right hh.le]
    · simp [hh,max_eq_left (le_of_not_gt hh)])

theorem manuscriptFieldBits_polytime :
    ComputableInPolyTime manuscriptFieldBits encUnary encUnary := by
  have hSum := unary_to_binary.comp (unary_add' (unary_add' outerDim_polytime innerDim_polytime) (const 1))
  have hB := binary_add' liftDegree_polytime (const 1)
  have hTarget : ComputableInPolyTime manuscriptTarget encUnary encNat := by
    refine (natMaximum_polytime (unary_to_binary.comp gridSide_polytime)
      (binary_mul' (binary_mul' (const 8) hSum) (binary_mul' hB hB))).of_enc_eq ?_
    intro n
    simp only [manuscriptTarget,pow_two,Function.comp_apply]
  have hP := binary_size.comp (binary_sub' hTarget (const 1))
  refine hP.of_enc_eq (fun n => ?_)
  have hh := bitGridSide_ge_four n
  have hn : 0 < manuscriptTarget n := lt_of_lt_of_le (by omega) (le_max_left ..)
  have he : Nat.clog 2 (manuscriptTarget n) = (manuscriptTarget n - 1).size := by
    have hmin := Nat.le_pow_clog (by decide : 1 < 2) (manuscriptTarget n)
    have hs := Nat.lt_size_self (manuscriptTarget n - 1)
    exact le_antisymm (Nat.clog_le_of_le_pow (by omega)) (Nat.size_le.mpr (by omega))
  simp only [Function.comp_apply,manuscriptFieldBits,he]

set_option exponentiation.threshold 2048 in
theorem manuscriptBudget_polytime :
    ComputableInPolyTime manuscriptBudget encUnary encUnary :=
  (unary_pow 792).comp (unary_mul' (const 2) padded_polytime)

theorem manuscriptDim_polytime :
    ComputableInPolyTime manuscriptDim encManuscriptInput encUnary :=
  (snd encUnary encBool).ite (innerDim_polytime.comp (fst encUnary encBool))
    (outerDim_polytime.comp (fst encUnary encBool))

/-- Search an irreducible field modulus with the very same checked polynomial
budget, rather than supplying it as an extra caller oracle. -/
def manuscriptFieldWord (n : ℕ) : Option (List Bool) :=
  nativeSearchModulus (manuscriptBudget n, manuscriptFieldBits n)

theorem manuscriptFieldWord_polytime :
    ComputableInPolyTime manuscriptFieldWord encUnary (encOption encBits) :=
  nativeSearchModulus_polytime.comp (manuscriptBudget_polytime.prod manuscriptFieldBits_polytime)

def manuscriptLineList (p : ℕ × Bool) : List PairCode :=
  (manuscriptFieldWord p.1).elim [] (fun w =>
    ordinaryLines ((manuscriptBudget p.1,manuscriptFieldBits p.1,manuscriptDim p),w))

theorem manuscriptLineList_polytime :
    ComputableInPolyTime manuscriptLineList encManuscriptInput (encList pairEncoding) := by
  have hp := fst encManuscriptInput encBits
  have hw := snd encManuscriptInput encBits
  have hn := hp.fst'
  have hB := manuscriptBudget_polytime.comp hn
  have hk := manuscriptFieldBits_polytime.comp hn
  have hd := manuscriptDim_polytime.comp hp
  exact optionElimWithInput (value := fun p : ℕ × Bool => manuscriptFieldWord p.1)
    (body := fun p w => ordinaryLines ((manuscriptBudget p.1,manuscriptFieldBits p.1,manuscriptDim p),w))
    (manuscriptFieldWord_polytime.comp (fst encUnary encBool)) (const [])
    (ordinaryLines_polytime.comp ((hB.prod (hk.prod hd)).prod hw))


private theorem existsMonicIrreducible (k : ℕ) (hk : 0 < k) :
    ∃ R : Polynomial (ZMod 2), R.Monic ∧ Irreducible R ∧ R.natDegree = k := by
  let P := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 k)
  have hD : P.dim = k := by
    calc
      _ = Fintype.card (Fin P.dim) := (Fintype.card_fin _).symm
      _ = Module.finrank (ZMod 2) (GaloisField 2 k) := (Module.finrank_eq_card_basis P.basis).symm
      _ = _ := GaloisField.finrank 2 (Nat.ne_of_gt hk)
  exact ⟨minpoly (ZMod 2) P.gen,minpoly.monic P.isIntegral_gen,minpoly.irreducible P.isIntegral_gen,
    P.natDegree_minpoly.trans hD⟩

private theorem anyPositiveModulus (k : ℕ) (hk : 0 < k) :
    ∃ M : Vector (ZMod 2) (k+1), searchBinaryModulus k = some M := by
  obtain ⟨R,hM,hI,hD⟩ := existsMonicIrreducible k hk
  cases hfind : searchBinaryModulus k with
  | some M => exact ⟨M,rfl⟩
  | none =>
    let w : Vector (ZMod 2) k := Vector.ofFn fun j => R.coeff j
    have hLead : (w.push (1 : ZMod 2)).get (Fin.last k) = 1 := Vector.getElem_push_eq
    have hC (r : ℕ) (hh : R.natDegree = r) :
        monicBinaryCandidate (fun j : Fin r => R.coeff j) = R := by
      subst r
      exact monicBinaryCandidate_surjective hM
    have hP : polynomialFromWire (w.push 1).get = R := by
      rw [polynomialFromWire_push_one]
      have he : w.get = fun j : Fin k => R.coeff j := by
        funext j
        change (Vector.ofFn (fun j : Fin k => R.coeff j.val))[j.val] = _
        exact Vector.getElem_ofFn _
      rw [he]
      exact hC k hD
    have hw : w.push 1 ∈ (binaryTailVectors k).map (fun v => v.push 1) :=
      List.mem_map.mpr ⟨w,binaryTailVectors_complete k w,rfl⟩
    have hn := (List.find?_eq_none.mp hfind) _ hw
    have hr := (checkBinaryModulus_exact hk _ hLead).mpr (hP.symm ▸ hI)
    exact (hn hr).elim

/-- The executable search finds a genuine degree-exact field for the
manuscript's line source; its output is not conditional on an oracle. -/
theorem manuscriptLineList_exact (p : ℕ × Bool) :
    ∃ M : Vector (ZMod 2) (manuscriptFieldBits p.1 + 1),
      (Modulus M).Monic ∧ Irreducible (Modulus M) ∧
      (Modulus M).natDegree = manuscriptFieldBits p.1 ∧
      M.get (Fin.last (manuscriptFieldBits p.1)) = 1 ∧
      manuscriptLineList p = ordinaryLines
        ((manuscriptBudget p.1,manuscriptFieldBits p.1,manuscriptDim p),residueBoolWord M) := by
  let k := manuscriptFieldBits p.1
  have hTarget : 1 < manuscriptTarget p.1 :=
    (show 1 < bitGridSide p.1 by have := bitGridSide_ge_four p.1; omega).trans_le (le_max_left ..)
  have hk : 0 < k := Nat.clog_pos (by decide) hTarget
  obtain ⟨M,hfind⟩ := anyPositiveModulus k hk
  obtain ⟨hm,hi,hd⟩ := searchBinaryModulus_sound hk hfind
  have hLead : M.get (Fin.last k) = 1 := by
    have h := List.mem_of_find?_eq_some hfind
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact Vector.getElem_push_eq
  refine ⟨M,hm,hi,hd,hLead,?_⟩
  have hCode : manuscriptFieldWord p.1 = some (residueBoolWord M) := by
    unfold manuscriptFieldWord
    rw [nativeSearchModulus_counted (manuscriptScalarBudget_admits p), chargedSearchModulus_exact]
    change (searchBinaryModulus k).map residueBoolWord = _
    rw [hfind]
    rfl
  simp only [manuscriptLineList,hCode,Option.elim_some]

end ManuscriptBudget

end HaltingLCS.NativeCVYLines

#print axioms HaltingLCS.NativeCVYLines.ordinaryLines_polytime
#print axioms HaltingLCS.NativeCVYLines.ordinaryLines_mem
#print axioms HaltingLCS.NativeCVYLines.ordinaryLineUniform
#print axioms HaltingLCS.NativeCVYLines.manuscriptBudget_admits
#print axioms HaltingLCS.NativeCVYLines.manuscriptLineList_polytime
#print axioms HaltingLCS.NativeCVYLines.manuscriptLineList_exact
