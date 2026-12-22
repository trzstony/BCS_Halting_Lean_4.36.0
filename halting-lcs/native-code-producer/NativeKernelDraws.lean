import NativeKernelResources
import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbientSupport
import NativeLegalViewPackets
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-! Ordered rational occurrences for the three branches of the kernel
test. Field-vector labels and line labels are native radix numbers,
and the input masses are retained verbatim before division by the
branch and direction denominators. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace HaltingLCS.NativeKernelDraws

open Turing.MultiTapeTM ComputableInPolyTime
open NativeCVYLines
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac value)
open Papers.LowTotalDegree
open ProjectionPCPFieldBitNativePointCode

abbrev Draw := ℕ × (ℕ × ℕ)
abbrev Occurrence := Draw × Fraction
def encDraw : Draw ↪ List Bool := encPair encNat (encPair encNat encNat)
def encOccurrence : Occurrence ↪ List Bool := encPair encDraw encFrac
def encOccurrences : List Occurrence ↪ List Bool := encList encOccurrence
def encLabels : List ℕ ↪ List Bool := encList encNat

abbrev Item := (ℕ × Fraction) × ℕ
def encItem : Item ↪ List Bool := encPair (encPair encNat encFrac) encNat

def makeOccurrence (branch : ℕ) (directions : ℕ) (x : Item) : Occurrence :=
  ((branch,x.1.1,x.2),(x.1.2.1,x.1.2.2 * (3 * directions)))

theorem makeOccurrence_polytime (branch : ℕ) :
    ComputableInPolyTime (fun x : ℕ × Item => makeOccurrence branch x.1 x.2)
      (encPair encUnary encItem) encOccurrence := by
  have h : ComputableInPolyTime (id : ℕ × Item → _) (encPair encUnary encItem)
      (encPair encUnary encItem) := id'
  have hn := unary_to_binary.comp h.fst'
  have hq := h.snd'.fst'.snd'
  exact ((const branch).prod (h.snd'.fst'.fst'.prod h.snd'.snd')).prod
    (hq.fst'.prod (binary_mul' hq.snd' (binary_mul' (const 3) hn)))

abbrev WithDirections := List ℕ × (ℕ × Fraction)
def encWithDirections : WithDirections ↪ List Bool :=
  encPair encLabels (encPair encNat encFrac)

def sampleDirections (branch : ℕ) (x : WithDirections) : List Occurrence :=
  x.1.map (fun d => makeOccurrence branch x.1.length (x.2,d))

attribute [local irreducible] makeOccurrence
theorem sampleDirections_polytime (branch : ℕ) :
    ComputableInPolyTime (sampleDirections branch) encWithDirections encOccurrences := by
  let e := encPair encUnary (encPair encNat encFrac)
  have h := fst encLabels (encPair encNat encFrac)
  have hpar : ComputableInPolyTime (fun x : WithDirections => (x.1.length,x.2))
      encWithDirections e := ((length_list encNat).comp h).prod (snd encLabels (encPair encNat encFrac))
  let t := fst e encNat
  have hargs : ComputableInPolyTime (fun x : (ℕ × (ℕ × Fraction)) × ℕ => (x.1.1,x.1.2,x.2))
      (encPair e encNat) (encPair encUnary encItem) :=
    t.fst'.prod (t.snd'.prod (snd e encNat))
  have hf := (makeOccurrence_polytime branch).comp hargs
  unfold sampleDirections
  exact mapWith hf hpar h

def sampleLines (ls : List PairCode) : List Occurrence :=
  ls.map fun p => ((0,p.1,p.2),(1,3 * ls.length))

theorem sampleLines_polytime : ComputableInPolyTime sampleLines (encList pairEncoding) encOccurrences := by
  let e := encList pairEncoding
  have hl := (length_list pairEncoding).comp (fst e pairEncoding)
  have hn := unary_to_binary.comp hl
  have hp := snd e pairEncoding
  have hq : ComputableInPolyTime (fun x : List PairCode × PairCode => (0,x.2))
      (encPair e pairEncoding) encDraw := (const 0).prod hp
  have hw : ComputableInPolyTime (fun x : List PairCode × PairCode => (1,3*x.1.length))
      (encPair e pairEncoding) encFrac := (const 1).prod (binary_mul' (const 3) hn)
  exact mapWithInput (id' : ComputableInPolyTime id e e) (hq.prod hw)

abbrev Branch := List ℕ × List (ℕ × Fraction)
def encBranch : Branch ↪ List Bool := encPair encLabels (encList (encPair encNat encFrac))

def sampleBranch (branch : ℕ) (x : Branch) : List Occurrence :=
  x.2.flatMap fun i => sampleDirections branch (x.1,i)

theorem sampleBranch_polytime (branch : ℕ) :
    ComputableInPolyTime (sampleBranch branch) encBranch encOccurrences := by
  let ei := encPair encNat encFrac
  have hd := (fst encLabels (encList ei)).comp (fst encBranch ei)
  exact flatMapWithInput (snd encLabels (encList ei))
    ((sampleDirections_polytime branch).comp (hd.prod (snd encBranch ei)))

def partialNames (ls : List ℕ) : List (ℕ × Fraction) :=
  ls.map fun j => (j,1,ls.length)

theorem partialNames_polytime :
    ComputableInPolyTime partialNames encLabels (encList (encPair encNat encFrac)) := by
  have hn := unary_to_binary.comp ((length_list encNat).comp (fst encLabels encNat))
  exact mapWithInput id' ((snd encLabels encNat).prod ((const 1).prod hn))

def pointLabels : ℕ × Bool → List ℕ :=
  (List.map nativePointCode) ∘ NativeCVYLines.ambient ∘ NativeKernelResources.profile

theorem pointLabels_polytime :
    ComputableInPolyTime pointLabels (encPair encUnary encBool) encLabels :=
  (ComputableInPolyTime.map nativePointCode_polytime).comp NativeKernelResources.ambient_polytime

theorem pointLabels_exact (p : ℕ × Bool) :
    pointLabels p = List.range (2 ^ ((NativeKernelResources.profile p).1.2.1 *
      (NativeKernelResources.profile p).1.2.2)) := by
  let prof := NativeKernelResources.profile p
  let k := prof.1.2.1
  let d := prof.1.2.2
  have hb : 2 ^ (k*d) ≤ Tuple.nativeLayoutFieldBudget prof.1.1 :=
    by
      have h : 2 ^ (k*d) ≤ prof.1.1 := NativeKernelResources.profile_admits p
      exact h.trans (by unfold Tuple.nativeLayoutFieldBudget; omega)
  unfold pointLabels NativeCVYLines.ambient
  simp only [Function.comp_apply, List.map_map]
  change (Tuple.nativeBoundedEnumeration (prof.1.1,k*d)).map
    (fun v => nativePointCode (ProjectionPCPFieldBitNativeChunks.chunks ((k,d),v))) =
      List.range (2 ^ (k*d))
  rw [Tuple.nativeBoundedEnumeration_exact hb, ← Tuple.native_enumList_eq_counted, Cslib.BitString.enumList_eq_ofFn]
  simp only [List.map_ofFn]
  have hfun (i : Fin (2 ^ (k*d))) :
      nativePointCode (ProjectionPCPFieldBitNativeChunks.chunks
        ((k,d),List.ofFn ((Cslib.BitString.equivFin (k*d)).symm i))) = i.val := by
    unfold nativePointCode
    rw [ProjectionPCPFieldBitNativeAmbientSupport.flatten_chunks _ _ _ (by simp)]
    rw [← Cslib.BitString.lowBits_eq_ofFn_equivFin_symm, ofBits_eq_lsbValue]
    exact Cslib.BitString.lsbValue_lowBits i.isLt
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn, List.getElem_range]
  exact hfun ⟨i,by simpa using hj⟩

abbrev Input := ℕ × List Fraction
def encInput : Input ↪ List Bool := encPair encUnary (encList encFrac)

def weightedNames (μ : List Fraction) : List (ℕ × Fraction) :=
  μ.zipIdx.map fun (p,j) => (j,p)

theorem weightedNames_polytime :
    ComputableInPolyTime weightedNames (encList encFrac) (encList (encPair encNat encFrac)) := by
  have hj := unary_to_binary.comp (snd encFrac encUnary)
  exact (ComputableInPolyTime.map (hj.prod (fst encFrac encUnary))).comp (zipIdx encFrac)

def linesOf (x : Input) : List Occurrence :=
  sampleLines (ordinaryLines (NativeKernelResources.profile (x.1,true)))
def partialOf (x : Input) : List Occurrence :=
  sampleBranch 1 (pointLabels (x.1,true),partialNames (pointLabels (x.1,false)))
def linkOf (x : Input) : List Occurrence :=
  sampleBranch 2 (pointLabels (x.1,true),weightedNames x.2)

def draws (x : Input) : List Occurrence := linesOf x ++ partialOf x ++ linkOf x

attribute [local irreducible] sampleLines sampleBranch partialNames weightedNames pointLabels
  NativeKernelResources.profile ordinaryLines

private theorem side_polytime (b : Bool) :
    ComputableInPolyTime (fun x : Input => (x.1,b)) encInput (encPair encUnary encBool) :=
  (fst encUnary (encList encFrac)).prod (const b)

theorem linesOf_polytime : ComputableInPolyTime linesOf encInput encOccurrences := by
  unfold linesOf
  exact sampleLines_polytime.comp (NativeKernelResources.lines_polytime.comp (side_polytime true))

theorem partialOf_polytime : ComputableInPolyTime partialOf encInput encOccurrences := by
  have hd := pointLabels_polytime.comp (side_polytime true)
  have hj := partialNames_polytime.comp (pointLabels_polytime.comp (side_polytime false))
  unfold partialOf
  exact (sampleBranch_polytime 1).comp (hd.prod hj)

theorem linkOf_polytime : ComputableInPolyTime linkOf encInput encOccurrences := by
  have hd := pointLabels_polytime.comp (side_polytime true)
  have hj := weightedNames_polytime.comp (snd encUnary (encList encFrac))
  unfold linkOf
  exact (sampleBranch_polytime 2).comp (hd.prod hj)

attribute [local irreducible] linesOf partialOf linkOf

theorem draws_polytime : ComputableInPolyTime draws encInput encOccurrences := by
  unfold draws
  have hp := (listAppend encOccurrence).comp (linesOf_polytime.prod partialOf_polytime)
  exact (listAppend encOccurrence).comp (hp.prod linkOf_polytime)

attribute [local semireducible] makeOccurrence sampleLines sampleBranch partialNames weightedNames pointLabels

theorem occurrence_mass (branch directions : ℕ) (x : Item) :
    value (makeOccurrence branch directions x).2 = value x.1.2 / 3 / directions := by
  unfold makeOccurrence value
  push_cast
  rw [div_div, div_div]

theorem direction_occurrences (branch : ℕ) (x : WithDirections) :
    (sampleDirections branch x).length = x.1.length := by simp [sampleDirections]

end HaltingLCS.NativeKernelDraws

#print axioms HaltingLCS.NativeKernelDraws.draws_polytime
#print axioms HaltingLCS.NativeKernelDraws.occurrence_mass
