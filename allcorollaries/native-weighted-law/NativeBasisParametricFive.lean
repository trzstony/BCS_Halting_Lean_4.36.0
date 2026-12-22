import NativeDetectorFidelity
import CanonicalFiveFamilies
import WeightedSupport

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-! A separate basis-parametric form of the five literal test families.
The default agrees with the checked literal law. Each root coefficient is
encoded by its actual bounded monomial bit row, with exact word collisions. -/

namespace HaltingLCS.NativeBasisParametricFive

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSExtendTable HaltingLCSRootWords
open HaltingGroupWitness
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis
open Papers.LowTotalDegree.Tuple (nativeFieldBit)
open HaltingLCS.NativeDetectorFidelity (bitZ nativeFieldBit_bitZ bitZ_nativeFieldBit)
open Module
open scoped BigOperators

noncomputable section

structure Bases (T : Wang.TileSet) where
  firstDim : ℕ
  relDim : ℕ
  first : Basis (Fin firstDim) (ZMod 2) (V1 T)
  rel : Basis (Fin relDim) (ZMod 2) (Rel T)

def defaultBases (T : Wang.TileSet) : Bases T :=
  ⟨_, _, HaltingLCS.LiteralTests.firstBasis T, HaltingLCS.LiteralTests.relBasis T⟩

variable {T : Wang.TileSet} (b : Bases T)

def law₁ : QuarterSampler (V1 T) := fromBasis b.first
def lawR : QuarterSampler (Rel T) := fromBasis b.rel
abbrev Seeds₁ := (law₁ b).Seed
abbrev SeedsR := (lawR b).Seed
abbrev Seeds₂ := Seeds₁ b × Seeds₁ b

def coeff₁ (z : Seeds₁ b) : BinaryAlgebra (TilingGenerator T.length) :=
  ((law₁ b).run z).val

def coeffR (z : SeedsR b) : BinaryAlgebra (TilingGenerator T.length) :=
  ((lawR b).run z).val.val

def coeff₂ (z : Seeds₂ b) : BinaryAlgebra (TilingGenerator T.length) :=
  (coefficientProduct 8 8 ((law₁ b).run z.1) ((law₁ b).run z.2)).val

theorem coeff₂_detects :
    Detecting (1/16) (fun z : Seeds₂ b => coefficientProduct 8 8 ((law₁ b).run z.1) ((law₁ b).run z.2)) :=
  coefficient16_product_detecting (law₁ b).run (law₁ b).detects

variable (r : ℕ) (hr : 4 < r)

abbrev RawName := HaltingLCSRootWords.Name r hr (BinaryAlgebra (TilingGenerator T.length))
abbrev Trial := Σ f : Family, Seeds r hr (SeedsR b) (Seeds₁ b) (Seeds₂ b) f

def word (s : Trial b r hr) : Word (RawName (T := T) r hr) :=
  test r hr _ _ _ (coeffR b) (coeff₁ b) (coeff₂ b) s.1 s.2

def weight (s : Trial b r hr) : ℚ :=
  seedWeight r hr _ _ _ s

theorem weight_pos (s : Trial b r hr) : 0 < weight b r hr s :=
  seedWeight_pos r hr _ _ _ s

theorem weight_sum : ∑ s, weight b r hr s = 1 := seedWeight_normalized r hr _ _ _

theorem word_tested (s : Trial b r hr) : Tested (relationSet T) (word b r hr s) :=
  tested r hr _ _ _ (P := relationSet T) (coeffR b) (coeff₁ b) (coeff₂ b)
    (fun z => ⟨(lawR b).run z, rfl⟩) s.1 s.2

theorem word_length (s : Trial b r hr) : (word b r hr s).length ≤ 5 :=
  tested_length (word_tested b r hr s)

theorem default_word (T : Wang.TileSet) (s : Trial (defaultBases T) r hr) :
    word (defaultBases T) r hr s = actualWords T r hr s.1 s.2 := rfl

def ValidName : RawName (T := T) r hr → Prop
  | .root _ _ _ a => a ∈ V2 T
  | .binary _ => True

theorem one_mem_V2 : (1 : BinaryAlgebra (TilingGenerator T.length)) ∈ V2 T := by
  change wordElement ([] : List (TilingGenerator T.length)) ∈ V2 T
  exact word_mem_coefficients [] (by simp)

theorem letter_valid (s : Trial b r hr) (l : RawName (T := T) r hr × Bool)
    (hl : l ∈ word b r hr s) : ValidName (T := T) r hr l.1 := by
  have h1 (z : Seeds₁ b) : coeff₁ b z ∈ V2 T :=
    coefficients_mono (by decide : 8 ≤ 16) ((law₁ b).run z).property
  have hR (z : SeedsR b) : coeffR b z ∈ V2 T :=
    coefficients_mono (by decide : 8 ≤ 16) ((lawR b).run z).val.property
  have h2 (z : Seeds₂ b) : coeff₂ b z ∈ V2 T :=
    (coefficientProduct 8 8 ((law₁ b).run z.1) ((law₁ b).run z.2)).property
  have hprod (a c : Seeds₁ b) : coeff₁ b a * coeff₁ b c ∈ V2 T := h2 (a,c)
  rcases s with ⟨f,z⟩
  cases f with
  | rel =>
    simp [word, test, relWord, letter] at hl
    rw [hl]
    exact hR z
  | table =>
    rcases z with ⟨g,h⟩ | p
    · simp [word, test, tableWord] at hl
      rcases hl with (rfl | rfl | rfl) <;> trivial
    · simp [word, test, idWord] at hl
      rcases hl with (rfl | rfl)
      · trivial
      · exact one_mem_V2
  | comm =>
    rcases z with ⟨p,a,c⟩
    simp [word, test, compatibleWord, MatrixGroupWords.wordComm, relWord, letter, wordInverse] at hl
    rcases hl with (rfl | rfl | rfl | rfl)
    all_goals exact h2 _
  | mul =>
    rcases z with ⟨p,a,c⟩
    simp [word, test, chainWord, MatrixGroupWords.wordComm, relWord, letter, wordInverse] at hl
    rcases hl with (rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact h1 _ | exact hprod _ _
  | perm =>
    rcases z with ⟨⟨σ,p⟩,a⟩
    simp [word, test, relabelWord] at hl
    rcases hl with (rfl | rfl | rfl | rfl)
    all_goals first | exact h1 _ | trivial

def indexWire : Index r → ℕ
  | .inl i => i.val
  | .inr (.inl i) => r + i.val
  | .inr (.inr _) => r + 6

theorem indexWire_injective : Function.Injective (indexWire r) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext h)
  · rcases j with j | j
    · have hi := i.isLt
      simp only [indexWire] at h
      omega
    · have hi := i.isLt
      simp only [indexWire] at h
      omega
  · rcases i with i | i
    · have hj := j.isLt
      simp only [indexWire] at h
      omega
    · have hj := j.isLt
      simp only [indexWire] at h
      omega
  · rcases i with i | i <;> rcases j with j | j
    · exact congrArg (fun a => Sum.inr (Sum.inl a)) (Fin.ext (by simpa [indexWire] using h))
    · have hi := i.isLt
      simp only [indexWire] at h
      omega
    · have hj := j.isLt
      simp only [indexWire] at h
      omega
    · congr

def coeffWire (x : V2 T) : List Bool :=
  List.ofFn (fun i => nativeFieldBit ((NativeWordBasis.basis (generatorEquiv T.length) 16).equivFun x i))

theorem coeffWire_injective : Function.Injective (coeffWire (T := T)) := by
  intro a c h
  apply (NativeWordBasis.basis (generatorEquiv T.length) 16).equivFun.injective
  funext i
  simpa only [bitZ_nativeFieldBit] using congrArg bitZ (congrFun (List.ofFn_injective h) i)

def tableWire (g : Table r) : List (List Bool) :=
  List.ofFn (fun i : Fin r => List.ofFn (fun j : Fin r => nativeFieldBit (g.val i j)))

theorem tableWire_injective : Function.Injective (tableWire (r := r)) := by
  intro g h he
  apply Subtype.ext
  ext i j
  simpa only [bitZ_nativeFieldBit] using
    congrArg bitZ (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective he) i)) j)

abbrev WireName := (ℕ × ℕ × List Bool) ⊕ List (List Bool)

def nameWire : {a : RawName (T := T) r hr // ValidName (T := T) r hr a} → WireName
  | ⟨.root i j _ a, h⟩ => .inl (indexWire r i, indexWire r j, coeffWire ⟨a,h⟩)
  | ⟨.binary g, _⟩ => .inr (tableWire r g)

theorem nameWire_injective : Function.Injective (nameWire (T := T) r hr) := by
  rintro ⟨a,ha⟩ ⟨c,hc⟩ h
  apply Subtype.ext
  cases a with
  | root i j h₁ a =>
    cases c with
    | root i' j' h₂ c =>
      have he := Sum.inl.inj h
      have ei := indexWire_injective r (congrArg Prod.fst he)
      have ej := indexWire_injective r (congrArg (fun p => p.2.1) he)
      have ec : a = c := congrArg Subtype.val
        (coeffWire_injective (T := T) (congrArg (fun p => p.2.2) he))
      subst i' j' c
      rfl
    | binary g => contradiction
  | binary g =>
    cases c with
    | root i j h' a => contradiction
    | binary g' =>
      exact congrArg HaltingLCSRootWords.Name.binary (tableWire_injective r (Sum.inr.inj h))

abbrev Valid := {a : RawName (T := T) r hr // ValidName (T := T) r hr a}

def certifiedWord (s : Trial b r hr) : List (Valid (T := T) r hr × Bool) :=
  (word b r hr s).attach.map (fun a =>
    (⟨a.val.1, letter_valid b r hr s a.val a.property⟩, a.val.2))

def wireWord (s : Trial b r hr) : List (WireName × Bool) :=
  (certifiedWord b r hr s).map (Prod.map (nameWire (T := T) r hr) id)

theorem certifiedWord_val (s : Trial b r hr) :
    (certifiedWord b r hr s).map (Prod.map Subtype.val id) = word b r hr s := by
  simp only [certifiedWord, List.map_map, Function.comp_def, Prod.map_apply, id_eq, Prod.eta]
  exact List.attach_map_subtype_val _

theorem wireWord_eq_iff (s t : Trial b r hr) :
    wireWord b r hr s = wireWord b r hr t ↔ word b r hr s = word b r hr t := by
  have hi : Function.Injective
      (Prod.map (nameWire (T := T) r hr) (id : Bool → Bool)) :=
    (nameWire_injective (T := T) r hr).prodMap Function.injective_id
  refine ⟨?_, ?_⟩
  · intro h
    have he := hi.list_map h
    rw [← certifiedWord_val b r hr s, ← certifiedWord_val b r hr t, he]
  · intro h
    unfold wireWord
    apply congrArg
    apply List.ext_getElem
    · simpa [certifiedWord] using congrArg List.length h
    · intro i hi hj
      have hi' : i < (word b r hr s).length := by
        simpa only [certifiedWord, List.length_map, List.length_attach] using hi
      have hj' : i < (word b r hr t).length := by
        simpa only [certifiedWord, List.length_map, List.length_attach] using hj
      have he := congrArg (fun w : Word (RawName (T := T) r hr) => w[i]?) h
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at he
      have he := Option.some.inj he
      simp only [certifiedWord, List.getElem_map, List.getElem_attach, Prod.mk.injEq, Subtype.ext_iff]
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

def compactMass (x : Set.range (wireWord b r hr)) : ℚ :=
  supportedWeight (wireWord b r hr) (weight b r hr) x

theorem compactMass_positive (x : Set.range (wireWord b r hr)) :
    0 < compactMass b r hr x :=
  supportedWeight_pos _ _ (weight_pos b r hr) x

theorem compactMass_at_occurrence (s : Trial b r hr) :
    compactMass b r hr ⟨wireWord b r hr s, s, rfl⟩ =
    supportedWeight (word b r hr) (weight b r hr) ⟨word b r hr s, s, rfl⟩ := by
  classical
  unfold compactMass supportedWeight
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : word b r hr x = word b r hr s
  · simp [hx, wireWord_eq_iff]
  · simp [hx, wireWord_eq_iff]

local instance : Fintype (Set.range (wireWord b r hr)) := Fintype.ofFinite _

theorem compactMass_normalized :
    (∑ x : Set.range (wireWord b r hr), compactMass b r hr x) = 1 :=
  supportedWeight_sum _ _ (weight_sum b r hr)

end
end HaltingLCS.NativeBasisParametricFive

#print axioms HaltingLCS.NativeBasisParametricFive.default_word
#print axioms HaltingLCS.NativeBasisParametricFive.coeff₂_detects
#print axioms HaltingLCS.NativeBasisParametricFive.compactMass_positive
#print axioms HaltingLCS.NativeBasisParametricFive.compactMass_at_occurrence

#print axioms HaltingLCS.NativeBasisParametricFive.compactMass_normalized
