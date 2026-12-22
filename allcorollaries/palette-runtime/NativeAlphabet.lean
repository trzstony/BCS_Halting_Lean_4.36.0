import NativePalette
import NativeLocalRuleFidelity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-! Literal enumeration of each normalized site exactly once. Fixed
transition information is constant; input cursor addresses are emitted
using unary list indices converted to binary. -/

namespace HaltingLCS.NativeAlphabet

open Turing Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeWindowEnumeration (product_polytime)
open HaltingLCS.NativeTransitionLookup HaltingLCS.NativeLocalRule
open HaltingLCS.NativeLocalRuleFidelity
open HaltingLCS.NormalizationWirePolyTime HaltingLCS.MarkedReturn HaltingLCS.HardwiredInput

def flags : List Bool := [false, true]
def inputAddresses (xs : List ℕ) : List Address :=
  xs.zipIdx.flatMap (fun p => [(0, p.2), (1, p.2)]) ++ [(0, xs.length), (1, xs.length)]

theorem inputAddresses_polytime :
    ComputableInPolyTime inputAddresses (encList encNat) (encList encAddress) := by
  unfold inputAddresses
  apply listAppend'
  · refine flatMapWithInput (zipIdx encNat) ?_
    have hi := unary_to_binary.comp ((snd (encList encNat) (encPair encNat encUnary)).snd')
    exact ((const 0).prod hi).cons' (((const 1).prod hi).cons' (const []))
  · have hl := unary_to_binary.comp (length_list encNat)
    exact ((const 0).prod hl).cons' (((const 1).prod hl).cons' (const []))

def addresses (fixed : List Address) (xs : List ℕ) : List Address := inputAddresses xs ++ fixed

theorem addresses_polytime (fixed : List Address) :
    ComputableInPolyTime (addresses fixed) (encList encNat) (encList encAddress) :=
  listAppend' inputAddresses_polytime (const fixed)

def heads (fixed : List Address) (xs : List ℕ) : List Head :=
  absent :: (addresses fixed xs).map (fun p => (true, p))

theorem heads_polytime (fixed : List Address) :
    ComputableInPolyTime (heads fixed) (encList encNat) (encList encHead) :=
  (const absent).cons' ((map ((const true).prod id')).comp (addresses_polytime fixed))

def alphabet (symbols : List SymbolCode) (fixed : List Address) (xs : List ℕ) : List Site :=
  WangPatchCompiler.product flags (WangPatchCompiler.product flags
    (WangPatchCompiler.product symbols (heads fixed xs)))

theorem alphabet_polytime (symbols : List SymbolCode) (fixed : List Address) :
    ComputableInPolyTime (alphabet symbols fixed) (encList encNat) (encList encSite) :=
  product_polytime (const flags) (product_polytime (const flags)
    (product_polytime (const symbols) (heads_polytime fixed)))

section Fidelity

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {nq ns : ℕ}

def stableAddresses (eq : Λ ≃ Fin nq) : List Address :=
  (stableStates eq).map (fun s => stateCode (n := 0) eq (.inr s))

def controls (eq : Λ ≃ Fin nq) (n : ℕ) : List (Control n Λ) :=
  ((List.finRange n).flatMap (fun i => [writeInput i.castSucc, moveInput i.castSucc])) ++
    [writeInput (Fin.last n), moveInput (Fin.last n)] ++ (stableStates eq).map Sum.inr

def sites (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (n : ℕ) :
    List (SeparatorTableau.Site (Symbol Γ) (Control n Λ)) :=
  WangPatchCompiler.product flags (WangPatchCompiler.product flags
    (WangPatchCompiler.product (physicalAlphabet es) (none :: (controls eq n).map some)))

theorem stableAddresses_length (eq : Λ ≃ Fin nq) : (stableAddresses eq).length = 2 * nq + 3 := by
  simp [stableAddresses, stableStates, List.length_flatMap, Nat.mul_comm]

theorem controls_length (eq : Λ ≃ Fin nq) (n : ℕ) :
    (controls eq n).length = 2 * n + 2 + (2 * nq + 3) := by
  simp [controls, stableStates, List.length_flatMap, Nat.mul_comm, Nat.add_assoc] <;> omega

theorem mem_controls (eq : Λ ≃ Fin nq) (n : ℕ) (q : Control n Λ) : q ∈ controls eq n := by
  unfold controls
  rcases q with ⟨i, b⟩ | q
  · apply List.mem_append_left
    by_cases hi : i.val < n
    · apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨⟨i.val, hi⟩, List.mem_finRange _, ?_⟩
      cases b <;> simp [writeInput, moveInput, Fin.ext_iff]
    · have he : i = Fin.last n := Fin.ext (by
        simp only [Fin.val_last]
        have := i.isLt
        omega)
      subst i
      apply List.mem_append_right
      cases b <;> simp [writeInput, moveInput]
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨q, mem_stable eq q, rfl⟩)

theorem mem_sites (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (n : ℕ)
    (s : SeparatorTableau.Site (Symbol Γ) (Control n Λ)) : s ∈ sites eq es n := by
  have hprod {A B : Type} {xs : List A} {ys : List B} {a : A} {b : B} (ha : a ∈ xs)
      (hb : b ∈ ys) : (a, b) ∈ WangPatchCompiler.product xs ys :=
    List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  obtain ⟨v, h, a, q⟩ := s
  unfold sites
  apply hprod (by cases v <;> simp [flags])
  apply hprod (by cases h <;> simp [flags])
  apply hprod (mem_physicalAlphabet es a)
  cases q with
  | none => simp
  | some p => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, mem_controls eq n p, rfl⟩)

theorem inputAddresses_eq (xs : List ℕ) :
    inputAddresses xs =
      ((List.finRange xs.length).flatMap (fun i => [(0, i.val), (1, i.val)])) ++
        [(0, xs.length), (1, xs.length)] := by
  unfold inputAddresses
  congr 1
  have hh : xs.zipIdx = (List.finRange xs.length).map (fun i => (xs.get i, i.val)) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp [List.getElem_zipIdx, List.getElem_finRange, List.get_eq_getElem]
  rw [hh, List.flatMap_map]

theorem addresses_eq (eq : Λ ≃ Fin nq) (xs : List ℕ) :
    addresses (stableAddresses eq) xs = (controls eq xs.length).map (stateCode eq) := by
  simp only [addresses, inputAddresses_eq, controls, List.map_append, List.map_flatMap, List.map_map,
    List.map_cons, List.map_nil]
  congr 1
  apply List.map_congr_left
  intro q _
  rcases q with ⟨b, s⟩ | j
  · cases b <;> rfl
  · rfl

theorem siteCode_eq (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (xs : List ℕ) :
    alphabet ((physicalAlphabet es).map (symbolCode es)) (stableAddresses eq) xs =
      (sites eq es xs.length).map (siteCode eq es) := by
  simp only [alphabet, heads, addresses_eq, sites, WangPatchCompiler.product, List.map_flatMap,
    List.map_map, List.flatMap_map, Function.comp_def, List.map_cons]
  rfl

def fixedInput (M : TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns)
    (xs : List ℕ) : NativePalette.Input :=
  ((fixedSourceWire M eq es xs, symbolCode es default, symbolCode es leftMark),
    alphabet ((physicalAlphabet es).map (symbolCode es)) (stableAddresses eq) xs)

theorem fixedInput_polytime (M : TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) :
    ComputableInPolyTime (fixedInput M eq es) (encList encNat) NativePalette.encIn :=
  ((fixedSourceWire_polytime M eq es).prod ((const _).prod (const _))).prod (alphabet_polytime _ _)

theorem fixedInput_eq (M : TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (xs : List Γ) :
    fixedInput M eq es (xs.map fun a => (es a).val) =
      (codedEnv M xs eq es, (sites eq es xs.length).map (siteCode eq es)) := by
  rw [fixedInput, codedEnv, codedTable, siteCode_eq, List.length_map]

theorem fixedSourcePalette_polytime (M : TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) :
    ComputableInPolyTime (fun xs => NativePalette.palette (fixedInput M eq es xs)) (encList encNat)
      (encList NativeWindowEnumeration.encTileRow) :=
  NativePalette.palette_polytime.comp (fixedInput_polytime M eq es)

end Fidelity
end HaltingLCS.NativeAlphabet

#print axioms HaltingLCS.NativeAlphabet.fixedInput_eq
#print axioms HaltingLCS.NativeAlphabet.fixedSourcePalette_polytime
