module

public import Papers.LowTotalDegree.TupleDecodeComposition
public import Papers.LowTotalDegree.TupleAcceptance
import Mathlib.Tactic

/-! The final answers are obtained from each polynomial by zeroing coordinates
outside its own address block, reading the Boolean table, rounding its entries,
and applying the fixed encoding inverse (or the fixed default). -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open MvPolynomial Cslib.BitString

variable {I F : Type} [Field F] {s : ℕ}

/-- Extend one block's Boolean address by zero outside its embedding. -/
noncomputable def FiveLayout.blockPoint (L : FiveLayout I) (i : Fin 5)
    (y : Fin (L.width i) → Bool) : I → F := by
  classical
  exact fun j => if h : ∃ k, L.address i k = j then bitVal F (y h.choose) else 0

theorem FiveLayout.blockPoint_address (L : FiveLayout I) (i : Fin 5)
    (hinj : Function.Injective (L.address i)) (y : Fin (L.width i) → Bool) :
    (L.blockPoint i y : I → F) ∘ L.address i = bitPoint y := by
  classical
  funext k
  let h : ∃ j, L.address i j = L.address i k := ⟨k, rfl⟩
  have he : h.choose = k := hinj h.choose_spec
  change L.blockPoint i y (L.address i k) = bitVal F (y k)
  rw [FiveLayout.blockPoint, dite_eq_left h, he]

/-- Read the Boolean array by evaluation after setting all other variables to zero. -/
noncomputable def FiveLayout.readArray (L : FiveLayout I) (i : Fin 5) (p : MvPolynomial I F) :
    (Fin (L.width i) → Bool) → Bool :=
  fun y => roundBit (eval (L.blockPoint i y) p)

theorem FiveLayout.readArray_rename (L : FiveLayout I) (i : Fin 5)
    (hinj : Function.Injective (L.address i)) (p : MvPolynomial (Fin (L.width i)) F) :
    L.readArray i (rename (L.address i) p) = fun y => roundBit (eval (bitPoint y) p) := by
  funext y
  rw [FiveLayout.readArray, eval_rename, L.blockPoint_address i hinj]

/-- Use the unique encoded answer when the table is in the range, otherwise
the specified default. The definition has no dependence on the seed. -/
noncomputable def decodeEncoded {A T : Type} (encode : A → T) (default : A) (t : T) : A := by
  classical
  exact if h : ∃ a, encode a = t then h.choose else default

theorem decodeEncoded_encode {A T : Type} (enc : A → T) (hi : Function.Injective enc)
    (default : A) (a : A) : decodeEncoded enc default (enc a) = a := by
  classical
  let h : ∃ b, enc b = enc a := ⟨a, rfl⟩
  rw [decodeEncoded, dite_eq_left h]
  exact hi h.choose_spec

/-- A certificate plus block support forces acceptance of the two actual decoded
answers. The only circuit hypothesis used here is soundness of the accepting
extension relation for satisfying Boolean arrays. -/
theorem FiveLayout.decoded_acceptance [Fintype I] {A B : Type}
    (L : FiveLayout I) (G : CircuitCheck I s) (hinj : ∀ i, Function.Injective (L.address i))
    (enc₁ : A → (Fin (L.width 0) → Bool) → Bool)
    (enc₂ : B → (Fin (L.width 1) → Bool) → Bool)
    (henc₁ : Function.Injective enc₁) (henc₂ : Function.Injective enc₂)
    (def₁ : A) (def₂ : B) (accept : A → B → Prop)
    (hExtend : ∀ a : L.Arrays, L.satisfies G a →
      ∃ l r, enc₁ l = a 0 ∧ enc₂ r = a 1 ∧ accept l r)
    (g : Fin 5 → MvPolynomial I F) (c : I → MvPolynomial I F)
    (hid : L.identityLeft G g = certificateRight c)
    (hblocks : ∀ i, ∃ p : MvPolynomial (Fin (L.width i)) F, g i = rename (L.address i) p) :
    accept (decodeEncoded enc₁ def₁ (L.readArray 0 (g 0)))
      (decodeEncoded enc₂ def₂ (L.readArray 1 (g 1))) := by
  classical
  choose p hp using hblocks
  have hid' : L.identityLeft G (fun i => rename (L.address i) (p i)) = certificateRight c := by
    rw [show (fun i => rename (L.address i) (p i)) = g from (funext hp).symm]
    exact hid
  have hs := L.satisfies_of_identity G p c hid'
  obtain ⟨l, r, hl, hr, ha⟩ := hExtend (L.decodeArrays p) hs
  rw [hp 0, hp 1, L.readArray_rename _ (hinj 0), L.readArray_rename _ (hinj 1),
    show (fun y => roundBit (eval (bitPoint y) (p 0))) = enc₁ l from hl.symm,
    show (fun y => roundBit (eval (bitPoint y) (p 1))) = enc₂ r from hr.symm]
  simpa only [decodeEncoded_encode enc₁ henc₁, decodeEncoded_encode enc₂ henc₂] using ha

end Papers.LowTotalDegree.Tuple
