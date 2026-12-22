import SeparatorWindowCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Native binary enumeration of six-cell windows, and the exact colors and
center mark of the existing Wang compiler. This stage is parameterized by
native certificates for candidate acceptance and the center mark. -/

namespace HaltingLCS.NativeWindowEnumeration

open Papers.LowTotalDegree.BCSHalting
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Triple (A : Type) := A × A × A
abbrev Patch (A : Type) := Triple A × Triple A
abbrev Colors := ℕ × ℕ × ℕ × ℕ
abbrev TileRow := Colors × Bool

def encTriple {A : Type} (enc : A ↪ List Bool) : Triple A ↪ List Bool :=
  encPair enc (encPair enc enc)
def encPatch {A : Type} (enc : A ↪ List Bool) : Patch A ↪ List Bool :=
  encPair (encTriple enc) (encTriple enc)
def encColors : Colors ↪ List Bool := encPair encNat (encPair encNat (encPair encNat encNat))
def encTileRow : TileRow ↪ List Bool := encPair encColors encBool

theorem product_polytime {A B : Type} {X : Type} {encIn : X ↪ List Bool}
    {ea : A ↪ List Bool} {eb : B ↪ List Bool} {f : X → List A} {g : X → List B}
    (hf : ComputableInPolyTime f encIn (encList ea))
    (hg : ComputableInPolyTime g encIn (encList eb)) :
    ComputableInPolyTime (fun x => WangPatchCompiler.product (f x) (g x)) encIn
      (encList (encPair ea eb)) := by
  unfold WangPatchCompiler.product
  refine flatMapWithInput hf ?_
  refine mapWithInput (hg.comp (fst encIn ea)) ?_
  exact ((fst (encPair encIn ea) eb).snd').prod (snd (encPair encIn ea) eb)

def windows {A : Type} (alphabet : List A) : List (Patch A) :=
  let oneRow := WangPatchCompiler.product alphabet (WangPatchCompiler.product alphabet alphabet)
  WangPatchCompiler.product oneRow oneRow

theorem windows_polytime {A : Type} (enc : A ↪ List Bool) :
    ComputableInPolyTime (windows (A := A)) (encList enc) (encList (encPatch enc)) := by
  exact product_polytime (product_polytime id' (product_polytime id' id'))
    (product_polytime id' (product_polytime id' id'))

def mapPatch {A B : Type} (f : A → B) (p : Patch A) : Patch B :=
  ((f p.1.1, f p.1.2.1, f p.1.2.2), (f p.2.1, f p.2.2.1, f p.2.2.2))

private theorem map_product {A B C D : Type} (f : A → C) (g : B → D)
    (xs : List A) (ys : List B) :
    (WangPatchCompiler.product xs ys).map (Prod.map f g) =
      WangPatchCompiler.product (xs.map f) (ys.map g) := by
  simp only [WangPatchCompiler.product, List.map_flatMap, List.map_map, List.flatMap_map,
    Function.comp_def, Prod.map_apply]

theorem map_windows {A B : Type} (f : A → B) (alphabet : List A) :
    (windows alphabet).map (mapPatch f) = windows (alphabet.map f) := by
  unfold windows
  change (WangPatchCompiler.product _ _).map
    (Prod.map (Prod.map f (Prod.map f f)) (Prod.map f (Prod.map f f))) = _
  simp only [map_product]

/-- The arithmetic implementation of Mathlib pairing. This is the same
binary-arithmetic reduction used by pinned Cslib's BinaryPair module;
it is replayed here because this dependency is not in the shared build. -/
@[fun_prop]
theorem binaryPair {X : Type} {enc : X ↪ List Bool} {f g : X → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => Nat.pair (f x) (g x)) enc encNat := by
  unfold Nat.pair
  exact ite_decide (binary_lt' hf hg) (binary_add' (binary_mul' hg hg) hf)
    (binary_add' (binary_add' (binary_mul' hf hf) hf) hg)

def pairTriple (p : Triple ℕ) : ℕ := Nat.pair p.1 (Nat.pair p.2.1 p.2.2)

/-- Exact Mathlib Encodable colors, for the order north/south/east/west. -/
def colors (p : Patch ℕ) : Colors :=
  (pairTriple p.2, pairTriple p.1,
    Nat.pair (Nat.pair p.1.2.1 p.1.2.2) (Nat.pair p.2.2.1 p.2.2.2),
    Nat.pair (Nat.pair p.1.1 p.1.2.1) (Nat.pair p.2.1 p.2.2.1))

theorem colors_polytime : ComputableInPolyTime colors (encPatch encNat) encColors := by
  let ep := encPair (encPair encNat (encPair encNat encNat))
    (encPair encNat (encPair encNat encNat))
  have h : ComputableInPolyTime (id : Patch ℕ → Patch ℕ) ep ep := id'
  have a := h.fst'.fst'
  have b := h.fst'.snd'.fst'
  have c := h.fst'.snd'.snd'
  have d := h.snd'.fst'
  have e := h.snd'.snd'.fst'
  have f := h.snd'.snd'.snd'
  exact (binaryPair d (binaryPair e f)).prod ((binaryPair a (binaryPair b c)).prod
    ((binaryPair (binaryPair b c) (binaryPair e f)).prod
      (binaryPair (binaryPair a b) (binaryPair d e))))

theorem colors_agree {k : ℕ} (p : WangPatchCompiler.Patch k) :
    colors (mapPatch Fin.val p) = (WangPatchCompiler.tile p).toTuple := rfl

def markedPalette {X : Type} (alphabet : X → List ℕ) (ok : X → Patch ℕ → Bool)
    (marked : X → ℕ → Bool) (x : X) : List TileRow :=
  ((windows (alphabet x)).filter (ok x)).map fun p => (colors p, marked x p.1.2.1)

theorem markedPalette_polytime {X : Type} {enc : X ↪ List Bool}
    {alphabet : X → List ℕ} {ok : X → Patch ℕ → Bool} {marked : X → ℕ → Bool}
    (ha : ComputableInPolyTime alphabet enc (encList encNat))
    (hok : ComputableInPolyTime (fun p : X × Patch ℕ => ok p.1 p.2)
      (encPair enc (encPatch encNat)) encBool)
    (hm : ComputableInPolyTime (fun p : X × ℕ => marked p.1 p.2)
      (encPair enc encNat) encBool) :
    ComputableInPolyTime (markedPalette alphabet ok marked) enc (encList encTileRow) := by
  unfold markedPalette
  refine mapWithInput (filterWithInput (windows_polytime encNat |>.comp ha) hok) ?_
  let ep := encPatch encNat
  have hl : ComputableInPolyTime (fun p : X × Patch ℕ => p.1) (encPair enc ep) enc :=
    fst enc ep
  have hp : ComputableInPolyTime (fun p : X × Patch ℕ => p.2) (encPair enc ep) ep :=
    snd enc ep
  have hc : ComputableInPolyTime (fun p : X × Patch ℕ => p.2.1.2.1)
      (encPair enc ep) encNat := hp.fst'.snd'.fst'
  exact (colors_polytime.comp hp).prod (hm.comp (hl.prod hc))

/-- List-level fidelity: the old indexed tile set and its mark, including
its enumeration order and the actual integer edge colors. -/
theorem markedPalette_agree {X : Type} (x : X) (k : ℕ)
    (ok : X → Patch ℕ → Bool) (marked : X → ℕ → Bool) (valid : WangPatchCompiler.Patch k → Bool)
    (hvalid : ∀ p, ok x (mapPatch Fin.val p) = valid p) :
    markedPalette (fun _ => (List.finRange k).map Fin.val) ok marked x =
      (WangPatchCompiler.allowed valid).map fun p =>
        ((WangPatchCompiler.tile p).toTuple, marked x p.1.2.1.val) := by
  unfold markedPalette WangPatchCompiler.allowed
  rw [← map_windows, List.filter_map, List.map_map]
  congr 1
  · exact List.filter_congr (fun p _ => hvalid p)

end HaltingLCS.NativeWindowEnumeration

#print axioms HaltingLCS.NativeWindowEnumeration.markedPalette_polytime
#print axioms HaltingLCS.NativeWindowEnumeration.markedPalette_agree
