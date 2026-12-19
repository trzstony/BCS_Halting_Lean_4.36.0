module

public import VidickTaggedData
public import Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianRecursion
import Mathlib.Tactic

/-! Primitive recursion for the same integer game data whose wire laws
were verified in VidickTaggedData, without conversion through real weights. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.VidickTaggedComputability

open Primrec PrimitiveGaussianCodes PrimitiveGaussianRecursion TaggedRawVerifierWeights
open VidickTaggedData VerifierWireFormat SampledComparisonGame HaltingGameValue

theorem rowTag_rec : Primrec rowTag := nat_mul.comp (const 2) Primrec.encode
theorem varTag_rec : Primrec varTag := succ.comp (nat_mul.comp (const 2) .id)

theorem commonDen_rec : Primrec commonDen := by
  have hd : Primrec fun L : List EncodedRow => L.map (denominator ∘ Prod.snd) :=
    list_map .id ((denominator_rec.comp (snd : Primrec (Prod.snd : EncodedRow → RatCode))).comp snd).to₂
  have hp : Primrec (List.prod : List ℕ → ℕ) :=
    list_foldr .id (const 1) ((nat_mul.comp fst snd).comp snd).to₂
  exact hp.comp hd

theorem scaledMass_rec : Primrec₂ scaledMass := by
  change Primrec (fun p : ℕ × RatCode => scaledMass p.1 p.2)
  exact nat_mul.comp (nat_div.comp fst (denominator_rec.comp snd))
    (nat_sub.comp (fst.comp snd) (fst.comp (snd.comp snd)))

theorem atSlot_rec (i : Fin 3) : Primrec fun r : EncodedRow => (decode r).atSlot i := by
  fin_cases i
  · exact fst.comp fst
  · exact fst.comp (snd.comp fst)
  · exact fst.comp (snd.comp (snd.comp fst))

theorem rowRhs_rec : Primrec fun r : EncodedRow => (decode r).rhs :=
  snd.comp (snd.comp (snd.comp fst))

theorem slotCode_rec (i : Fin 3) : Primrec fun p : ℕ × EncodedRow => slotCode p.1 p.2 i :=
  (rowTag_rec.comp (fst.comp snd)).pair
    ((varTag_rec.comp ((atSlot_rec i).comp snd)).pair (scaledMass_rec.comp fst (snd.comp snd)))

theorem listThree_rec {α β : Type} [Primcodable α] [Primcodable β]
    {f g h : α → β} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun x => [f x, g x, h x] :=
  list_cons.comp hf (list_cons.comp hg (list_cons.comp hh (const [])))

theorem slots_rec : Primrec₂ slots :=
  (listThree_rec (slotCode_rec 0) (slotCode_rec 1) (slotCode_rec 2)).to₂

theorem weightList_rec : Primrec₂ weightList :=
  (list_flatMap snd ((slots_rec.comp (fst.comp fst) snd).to₂)).to₂

theorem decodeA_rec : Primrec decodeA := by
  let h (n : ℕ) := (Primrec.eq.comp (nat_mod.comp (nat_div.comp .id (const n)) (const 2))
    (const 1)).decide
  have h₀ : Primrec (fun a : ℕ => decide (a % 2 = 1)) :=
    (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 1)).decide
  exact h₀.pair ((h 2).pair (h 4))

theorem allow_rec (i : Fin 3) :
    Primrec fun p : EncodedRow × ℕ × ℕ => allow p.1 i p.2.1 p.2.2 := by
  have ha : Primrec fun p : EncodedRow × ℕ × ℕ => p.2.1 := fst.comp snd
  have hb : Primrec fun p : EncodedRow × ℕ × ℕ => p.2.2 := snd.comp snd
  have hA := decodeA_rec.comp ha
  have hp := (Primrec.dom_finite (parity3 : Answer → Bool)).comp hA
  have hs := (Primrec.dom_finite (fun a : Answer => responseAtSlot a i)).comp hA
  have hbr := (Primrec.eq.comp hb (const 1)).decide
  have rhs : Primrec fun p : EncodedRow × ℕ × ℕ => (decode p.1).rhs := rowRhs_rec.comp fst
  exact ((nat_lt.comp ha (const 8)).and ((nat_lt.comp hb (const 2)).and
    ((Primrec.eq.comp hp rhs).and (Primrec.eq.comp hs hbr)))).decide

def slotAccept (r : EncodedRow) (i : Fin 3) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun a => (List.range 2).filterMap fun b =>
    if allow r i a b then some (rowTag r.1, varTag ((decode r).atSlot i), a, b) else none

private theorem map_fixed_rec {α β σ : Type} [Primcodable α] [Primcodable σ]
    (L : List β) (f : α → β → σ) (h : ∀ b ∈ L, Primrec fun a => f a b) :
    Primrec fun a => L.map (f a) := by
  induction L with
  | nil => exact const []
  | cons b t ih =>
    exact list_cons.comp (h b List.mem_cons_self)
      (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem slotAccept_rec (i : Fin 3) : Primrec fun r => slotAccept r i := by
  let out (a b : ℕ) (r : EncodedRow) :=
    (rowTag r.1, varTag ((decode r).atSlot i), a, b)
  let opt (a b : ℕ) (r : EncodedRow) :=
    if allow r i a b then some (out a b r) else none
  have hOpt (a b : ℕ) : Primrec (opt a b) := by
    have hPack : Primrec fun r : EncodedRow => (r, a, b) := Primrec.id.pair (const (a, b))
    have hAllow := (allow_rec i).comp hPack
    have hOut : Primrec (out a b) := (rowTag_rec.comp fst).pair
      ((varTag_rec.comp (atSlot_rec i)).pair (const (a, b)))
    exact Primrec.ite (Primrec.eq.comp hAllow (const true)) (option_some_iff.mpr hOut) (const none)
  have hForA (a : ℕ) : Primrec fun r => (List.range 2).filterMap (fun b => opt a b r) := by
    have h := map_fixed_rec (List.range 2) (fun r b => (opt a b r).toList)
      (fun b _ => optionToList.comp (hOpt a b))
    exact (list_flatten.comp h).of_eq fun r => by
      rw [List.filterMap_eq_flatMap_toList, List.flatMap]
  exact list_flatten.comp (map_fixed_rec (List.range 8)
    (fun r a => (List.range 2).filterMap (fun b => opt a b r)) (fun a _ => hForA a))

theorem rowAcc_rec : Primrec rowAcc := by
  have h := listThree_rec (slotAccept_rec 0) (slotAccept_rec 1) (slotAccept_rec 2)
  exact list_flatten.comp h

theorem data_rec : Primrec data := by
  let α := List EncodedRow
  let β := List (ℕ × ℕ × ℕ)
  have hW : Primrec fun L : α => weightList (commonDen L) L :=
    weightList_rec.comp commonDen_rec .id
  have hMax : Primrec fun L : β => L.map (fun u => max u.1 u.2.1) :=
    list_map .id ((nat_max.comp fst (fst.comp snd)).comp snd).to₂
  have hFold : Primrec fun L : List ℕ => L.foldr max 0 :=
    list_foldr .id (const 0) ((nat_max.comp fst snd).comp snd).to₂
  have hA : Primrec fun L : α => L.flatMap rowAcc :=
    list_flatMap .id (rowAcc_rec.comp snd).to₂
  have hCode := ((hFold.comp hMax).comp hW).pair ((const (7 : ℕ)).pair (hW.pair hA))
  exact (Primrec.of_equiv_symm (e := GameData.equivTuple)).comp hCode

theorem data_computable : Computable data := data_rec.to_comp

theorem repack_rec : Primrec repack := by
  exact (fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair
    (fst.comp (snd.comp (snd.comp snd)))))).pair (snd.comp (snd.comp (snd.comp snd)))

theorem data_from_wire_computable :
    Computable fun L : List NumericWireCode.RowCode => data (L.map repack) :=
  data_computable.comp ((list_map .id (repack_rec.comp snd).to₂).to_comp)

end Papers.LowTotalDegree.BCSHalting.VidickTaggedComputability
