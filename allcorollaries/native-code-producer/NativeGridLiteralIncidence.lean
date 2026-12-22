import NativeGridLiteralNumericGame
import NativeHaltingLCSStatement

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire

open NativeFinalListGame NativeRowSyntax
open NativeHaltingLCSSpecification (Decoded)
open ExplicitCompiler OrderedEmitValue
open Papers.LowTotalDegree.BCSHalting SampledComparisonGame QuantumParallelRepetition
open scoped BigOperators

def rowEquiv (L : List FinalWord) : Fin (Decoded L).length ≃ Fin (rows L).length :=
  finCongr (by simp [Decoded, rows])

def originalIndex (L : List FinalWord) : Fin (Decoded L).length ≃ Fin L.length :=
  finCongr (by simp [Decoded])

theorem numeric_get_eq (L : List FinalWord) (i : Fin (Decoded L).length) :
    (rows L).get (rowEquiv L i) = numeric (L.get (originalIndex L i)) := by
  simp only [rows, List.get_eq_getElem, List.getElem_map]
  rfl

theorem decoded_get_eq (L : List FinalWord) (i : Fin (Decoded L).length) :
    (Decoded L).get i = decode (L.get (originalIndex L i)) := by
  exact List.getElem_map decode (l := L) (i := i.val) (h := i.isLt)

theorem numeric_name_at (r : FinalWord) (hr : ValidEncodedRow r) (s : Fin 3) :
    Encodable.encode (encodeName (literalNameAt (decode r) s)) = atSlot (numeric r) s := by
  rcases hr with ⟨h0,h1,h2⟩
  have encodePair (p : NameWord) : Encodable.encode p = Nat.pair p.1 (Encodable.encode p.2) := by
    rcases p with ⟨i,k⟩; rfl
  fin_cases s <;> simp [literalNameAt, decode, decodeName, encodeName, h0,h1,h2, numeric, atSlot, encodePair]

theorem numeric_row_distinct (r : FinalWord) (hr : ValidEncodedRow r) :
    (numeric r).1 ≠ (numeric r).2.1 ∧
    (numeric r).1 ≠ (numeric r).2.2.1 ∧
    (numeric r).2.1 ≠ (numeric r).2.2.1 := by
  obtain ⟨h01,h02,h12⟩ := ValidEncodedRow.distinct r hr
  exact ⟨fun h => h01 (Encodable.encode_injective h),
    fun h => h02 (Encodable.encode_injective h), fun h => h12 (Encodable.encode_injective h)⟩

theorem numeric_rows_distinct (L : List FinalWord) (hL : ∀ r ∈ L, ValidEncodedRow r) :
    ∀ r ∈ rows L, r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2.1 ∧ r.2.1 ≠ r.2.2.1 := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  exact numeric_row_distinct u (hL u hu)

theorem slotFin_atSlot (r : FinalWord) (hr : ValidEncodedRow r) (s : Fin 3) :
    slotFin (numeric r) (atSlot (numeric r) s) = s := by
  obtain ⟨h01,h02,h12⟩ := numeric_row_distinct r hr
  apply Fin.ext
  fin_cases s <;> simp [atSlot, slotFin, slot, h01,h02,h12]

noncomputable def numericName (L : List FinalWord) (hL : ∀ r ∈ L, ValidEncodedRow r)
    (v : Variable (Decoded L)) : Fin (bound (rows L)) := by
  refine ⟨Encodable.encode (encodeName v.val), ?_⟩
  obtain ⟨i,s,hs⟩ := mem_variableSet.mp v.property
  rw [← hs, decoded_get_eq, numeric_name_at _ (hL _ (List.get_mem _ _))]
  have h := bound_row (l := rows L) (r := numeric (L.get (originalIndex L i)))
    (List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩)
  exact (atSlot_le_maxRow _ _).trans_lt h

theorem numericName_val (L : List FinalWord) (hL : ∀ r ∈ L, ValidEncodedRow r)
    (v : Variable (Decoded L)) :
    (numericName L hL v).val = Encodable.encode (encodeName v.val) := by
  rfl

theorem numericName_injective (L : List FinalWord) (hL : ∀ r ∈ L, ValidEncodedRow r) :
    Function.Injective (numericName L hL) := by
  intro v w h
  apply Subtype.ext
  apply NativeFinalListGame.encodeName_injective
  apply Encodable.encode_injective
  exact congrArg Fin.val h

theorem numericSend_eq (L : List FinalWord) (hL : ∀ r ∈ L, ValidEncodedRow r)
    (v : Fin 3 × Fin (Decoded L).length) :
    sendNumeric (rows L) (v.1, rowEquiv L v.2) =
      numericName L hL (NativeFinalListGame.send (Decoded L) v) := by
  apply Fin.ext
  rw [numericName_val, show (NativeFinalListGame.send (Decoded L) v).val =
    literalNameAt ((Decoded L).get v.2) v.1 from rfl, decoded_get_eq,
    numeric_name_at _ (hL _ (List.get_mem _ _))]
  change atSlot ((rows L).get (rowEquiv L v.2)) v.1 = _
  rw [numeric_get_eq]

theorem numeric_mass_eq (L : List FinalWord) :
    mass (rows L) = NativeFinalListGame.listMass (Decoded L) := by
  simp [mass, NativeFinalListGame.listMass, Decoded, rows, Fintype.card_prod]

theorem rawWeight_eq (L : List FinalWord) (h : 0 < (rows L).length)
    (hL : ∀ r ∈ L, ValidEncodedRow r) :
    (rawGame (rows L) h).questionWeight =
      pushedWeight (fun _ => NativeFinalListGame.listMass (Decoded L))
        (rowEquiv L ∘ Prod.snd)
        (numericName L hL ∘ NativeFinalListGame.send (Decoded L)) := by
  funext x y
  unfold rawGame SampledComparisonGame.game pushedWeight
  symm
  apply Fintype.sum_equiv ((Equiv.refl (Fin 3)).prodCongr (rowEquiv L))
  rintro ⟨s,i⟩
  simp [Function.comp_apply, Prod.map, numericSend_eq L hL (s,i), numeric_mass_eq]

theorem support_predicate_eq (L : List FinalWord) (h : 0 < (rows L).length)
    (hL : ∀ r ∈ L, ValidEncodedRow r) [Nonempty (Fin (Decoded L).length)]
    (v : Fin 3 × Fin (Decoded L).length) (a : Answer) (b : Bool) :
    (NativeFinalListGame.game (Decoded L)).predicate v.2
      (NativeFinalListGame.send (Decoded L) v) a b =
      (rawGame (rows L) h).predicate (rowEquiv L v.2)
        (numericName L hL (NativeFinalListGame.send (Decoded L) v)) a b := by
  let r := L.get (originalIndex L v.2)
  have hr : ValidEncodedRow r := hL _ (List.get_mem _ _)
  change decide (parity3 a = ((Decoded L).get v.2).rhs ∧
    responseAtSlot a (NativeFinalListGame.nameSlot
      (literalNameAt ((Decoded L).get v.2) v.1)) = b) =
    decide (parity3 a = ((rows L).get (rowEquiv L v.2)).2.2.2 ∧
      responseAtSlot a (slotFin ((rows L).get (rowEquiv L v.2))
        (numericName L hL (NativeFinalListGame.send (Decoded L) v))) = b)
  have hn : ((rows L).get (rowEquiv L v.2)).2.2.2 = ((Decoded L).get v.2).rhs := by
    rw [numeric_get_eq, decoded_get_eq]
    rfl
  have hs₁ : NativeFinalListGame.nameSlot
      (literalNameAt ((Decoded L).get v.2) v.1) = v.1 := by
    rw [decoded_get_eq]
    exact literal_slot_of_valid r hr v.1
  have hs₂ : slotFin ((rows L).get (rowEquiv L v.2))
      (numericName L hL (NativeFinalListGame.send (Decoded L) v)) = v.1 := by
    rw [← numericSend_eq L hL v]
    change slotFin ((rows L).get (rowEquiv L v.2))
      (atSlot ((rows L).get (rowEquiv L v.2)) v.1) = v.1
    rw [numeric_get_eq]
    exact slotFin_atSlot r hr v.1
  rw [hn, hs₁, hs₂]

end HaltingLCS.NativeGridFeasibility.LiteralWire
