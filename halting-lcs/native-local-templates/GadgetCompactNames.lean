import GadgetCompactStructure
import GadgetEncodedInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-! Polynomial binary-time active name compaction and the dense final emitter. -/
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace HaltingLCS.NativeLocalTemplates

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeOrderedEmitter HaltingLCS.NativeRowSyntax

theorem rowNames_polytime : ComputableInPolyTime rowNames encRow encPlainWord := by
  have h : ComputableInPolyTime (id : NumRow → NumRow) encRow encRow := id'
  exact h.fst'.cons' (h.snd'.fst'.cons' (h.snd'.snd'.fst'.cons' (const [])))

theorem rawNames_polytime : ComputableInPolyTime rawNames encWeightedRows encPlainWord := by
  exact flatMapWithInput id' ((rowNames_polytime.comp (fst encRow encMass)).comp
    (snd encWeightedRows (encPair encRow encMass)))

theorem usedNames_polytime : ComputableInPolyTime usedNames encWeightedRows encPlainWord := by
  exact eraseDupsByWithInput rawNames_polytime
    (decide_eq' (fst (encPair encWeightedRows encNat) encNat).snd'
      (snd (encPair encWeightedRows encNat) encNat))

def encCompactOne : (List ℕ × (NumRow × Weight)) ↪ List Bool :=
  encPair encPlainWord (encPair encRow encMass)

theorem compactOne_polytime :
    ComputableInPolyTime (fun x : List ℕ × (NumRow × Weight) => compactOne x.1 x.2)
      encCompactOne (encPair encRow encMass) := by
  have h : ComputableInPolyTime (id : List ℕ × (NumRow × Weight) → List ℕ × (NumRow × Weight))
      encCompactOne encCompactOne := id'
  have hi {f : (List ℕ × (NumRow × Weight)) → ℕ}
      (hf : ComputableInPolyTime f encCompactOne encNat) :
      ComputableInPolyTime (fun x => firstIndex x.1 (f x)) encCompactOne encNat :=
    unary_to_binary.comp (firstIndex_polytime.comp (h.fst'.prod hf))
  have hy := h.snd'.fst'
  exact ((hi hy.fst').prod ((hi hy.snd'.fst').prod
    ((hi hy.snd'.snd'.fst').prod hy.snd'.snd'.snd'))).prod h.snd'.snd'

attribute [local irreducible] compactOne usedNames

theorem compactRows_polytime : ComputableInPolyTime compactRows encWeightedRows encWeightedRows := by
  let ec := encPair encWeightedRows (encPair encRow encMass)
  have h : ComputableInPolyTime
      (fun x : WeightedRows × (NumRow × Weight) => x.1) ec encWeightedRows :=
    fst encWeightedRows (encPair encRow encMass)
  have hr : ComputableInPolyTime
      (fun x : WeightedRows × (NumRow × Weight) => x.2) ec (encPair encRow encMass) :=
    snd encWeightedRows (encPair encRow encMass)
  have hi : ComputableInPolyTime
      (fun x : WeightedRows × (NumRow × Weight) => (usedNames x.1, x.2)) ec encCompactOne :=
    (usedNames_polytime.comp h).prod hr
  have hh : ComputableInPolyTime
      (fun x : WeightedRows × (NumRow × Weight) => compactOne (usedNames x.1) x.2)
      ec (encPair encRow encMass) := by
    simpa only [Function.comp_def] using compactOne_polytime.comp hi
  unfold compactRows
  exact mapWithInput (id' (encIn := encWeightedRows)) hh

def compileCompactFinal (L k : ℕ) (x : SignedInput) :=
  HaltingLCS.NativeOrderedEmitter.orderedWeightedEmit k (compactRows (compileSignedDirect L x))

theorem compileCompactFinal_polytime (L k : ℕ) :
    ComputableInPolyTime (compileCompactFinal L k) encSignedInput
      (encList HaltingLCS.NativeRowEmitter.finalEncoding) :=
  (HaltingLCS.NativeOrderedEmitter.orderedWeightedEmit_polytime k).comp
    (compactRows_polytime.comp (compileSignedDirect_polytime L))

theorem compactRows_valid (rs : WeightedRows) (h : ∀ a ∈ rs, ValidMass a.2) :
    ∀ a ∈ compactRows rs, ValidMass a.2 := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simpa only [compactOne] using h b hb

theorem compileCompactFinal_exact (L k : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (hv : ∀ y ∈ x.1, ValidMass y.2) :
    compileCompactFinal L k x =
      (HaltingLCS.SortedBaseRows.orderedEmit
        (HaltingLCS.ExplicitCompiler.uniformize
          (originalWeightedRows (compactRows (compileSigned L x)))).toArray k).map encodeFinal := by
  unfold compileCompactFinal
  rw [compileSignedDirect_eq]
  exact orderedWeightedEmit_exact k (compactRows (compileSigned L x))
    (compactRows_valid _ (compileSigned_valid L x h hs hv))

def compileEncodedCompactFinal {A : Type} (enc : A ↪ List Bool) (L k : ℕ) (x : EncodedInput A) :=
  compileCompactFinal L k (digitize enc x)

theorem compileEncodedCompactFinal_polytime {A : Type} (enc : A ↪ List Bool) (L k : ℕ) :
    ComputableInPolyTime (compileEncodedCompactFinal enc L k) (encSourceInput enc)
      (encList HaltingLCS.NativeRowEmitter.finalEncoding) :=
  (compileCompactFinal_polytime L k).comp (digitize_polytime enc)

end HaltingLCS.NativeLocalTemplates
