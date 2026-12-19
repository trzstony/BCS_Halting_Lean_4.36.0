module

public import VidickTaggedData
public import Papers.LowTotalDegree.BCSHalting.LiveVerifierQuestionValue
public import Papers.LowTotalDegree.BCSHalting.PositiveVerifierWire
import Mathlib.Tactic

/-! Exact unrestricted value of a positive serialized three-variable
wire table in the numerical GameData used by the lower semidecider. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.VidickSerializedValue

open QuantumParallelRepetition SampledComparisonGame
open ThreeVariableVerifierCore (Equation)
open TaggedRawVerifierWeights VidickTaggedData VerifierWireFormat RationalVerifierCode
open HaltingGameValue

variable {J V : Type} [Fintype J] [Fintype V] [Encodable J] [Encodable V] [DecidableEq V]

def mixedGame {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : Game X Y A B :=
  ⟨G.μ, G.μ_nonneg, G.μ_sum_one, G.D⟩

def num (b : Bool) : ℕ := if b then 1 else 0

def encodeA (a : Answer) : Fin 8 :=
  ⟨num a.1 + 2 * num a.2.1 + 4 * num a.2.2, by
    rcases a with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide⟩

def encodeB (b : Bool) : Fin 8 :=
  ⟨num b, by cases b <;> decide⟩

theorem decode_encodeA (a : Answer) : decodeA (encodeA a).val = a := by
  rcases a with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem encode_decodeA (a : Fin 8) : encodeA (decodeA a.val) = a := by
  fin_cases a <;> rfl

theorem encodeA_injective : Function.Injective encodeA := by
  intro a b h
  simpa only [decode_encodeA] using congrArg (fun x : Fin 8 => decodeA x.val) h

theorem encodeB_injective : Function.Injective encodeB := by
  intro a b h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp_all [encodeB, num]

theorem encodeB_lt (b : Bool) : (encodeB b).val < 2 := by cases b <;> decide

theorem encodeB_read (b : Bool) : decide ((encodeB b).val = 1) = b := by cases b <;> rfl

def small (L : List EncodedRow) :
    Game (Fin ((data L).nX + 1)) (Fin ((data L).nX + 1)) Answer Bool where
  questionWeight := (data L).game.μ
  weight_nonneg := (data L).game.μ_nonneg
  weight_normalized := (data L).game.μ_sum_one
  predicate p q a b := (data L).game.D p q (encodeA a) (encodeB b)

theorem raw_value_small (L : List EncodedRow) :
    MIPRE.quantumValue (data L).game = entangledValue (small L) := by
  trans entangledValue (mixedGame (data L).game)
  · exact VidickGameValueBridge.value_eq (mixedGame (data L).game)
  · apply TaggedVerifierValue.padded_value (small L) (mixedGame (data L).game)
      ⟨encodeA, encodeA_injective⟩ ⟨encodeB, encodeB_injective⟩ rfl (fun _ _ _ _ => rfl)
    intro p q a b hab
    have ha := (mem_acc_iff L p.val q.val a.val b.val).1
      (of_decide_eq_true ((tagged_game_predicate L p q a b).symm ▸ hab))
    obtain ⟨r, _, i, _, _, hi⟩ := ha
    have hb : b.val < 2 := (of_decide_eq_true hi).2.1
    refine ⟨⟨decodeA a.val, encode_decodeA a⟩, ⟨decide (b.val = 1), ?_⟩⟩
    apply Fin.ext
    change (encodeB (decide (b.val = 1))).val = b.val
    by_cases he : b.val = 1
    · simp [encodeB, num, he]
    · have hz : b.val = 0 := by omega
      simp [encodeB, num, hz]

theorem slots_mem_weightList (L : List EncodedRow) {r : EncodedRow}
    (hr : r ∈ L) (i : Fin 3) : slotCode (commonDen L) r i ∈ weightList (commonDen L) L := by
  apply List.mem_flatMap.mpr
  refine ⟨r, hr, ?_⟩
  fin_cases i <;> simp [slots]

theorem slot_names_bound (L : List EncodedRow) {r : EncodedRow} (hr : r ∈ L) (i : Fin 3) :
    rowTag r.1 ≤ (data L).nX ∧ varTag ((decode r).atSlot i) ≤ (data L).nX := by
  have hm := coordinate_bound (weightList (commonDen L) L) (slots_mem_weightList L hr i)
  exact ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩

theorem exists_slot_of_raw_pos (L : List EncodedRow) (p q : ℕ)
    (h : 0 < (data L).questionWeight p q) :
    ∃ r ∈ L, ∃ i : Fin 3, p = rowTag r.1 ∧ q = varTag ((decode r).atSlot i) := by
  classical
  by_contra! hn
  have he : (data L).questionWeight p q = 0 := by
    change flatWeight (weightList (commonDen L) L) p q = 0
    have hz : (weightList (commonDen L) L).filter (fun t => decide (t.1 = p ∧ t.2.1 = q)) =
        [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨hs, he⟩ := List.mem_filter.mp hz
      obtain ⟨r, hr, hk⟩ := List.mem_flatMap.mp hs
      have hm (i : Fin 3) (hi : z = slotCode (commonDen L) r i) : False := by
        subst z
        have hb := of_decide_eq_true he
        exact hn r hr i hb.1.symm hb.2.symm
      change z ∈ [slotCode _ r 0, slotCode _ r 1, slotCode _ r 2] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with h | h | h
      · exact hm 0 h
      · exact hm 1 h
      · exact hm 2 h
    rw [flatWeight, hz]
    rfl
  exact h.ne' he

theorem exists_slot_of_wire_ne (L : List EncodedRow) (e : EquationKey) (v : ℕ)
    (h : wireWeight (L.map decode) e v ≠ 0) :
    ∃ r ∈ L, ∃ i : Fin 3, r.1 = e ∧ (decode r).atSlot i = v := by
  classical
  rw [wireWeight, List.map_map] at h
  by_contra! hn
  apply h
  have hz : ∀ r ∈ L, (∑ i : Fin 3,
        if (decode r).key = e ∧ (decode r).atSlot i = v then (decode r).mass / 3 else 0) = 0 := by
    intro r hr
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right fun hp => hn r hr i hp.1 hp.2
  exact List.sum_eq_zero (by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact hz r hr)

variable (C : Code J V) (L : List EncodedRow)

theorem source_mem (hL : L.map decode = PositiveVerifierWire.support (serialize C))
    {r : EncodedRow} (hr : r ∈ L) : ∃ j, encodeRow C j = decode r := by
  apply (mem_serialize C _).1
  have hm : decode r ∈ L.map decode := List.mem_map_of_mem hr
  rw [hL] at hm
  exact (List.mem_filter.mp hm).1

theorem source_normalized (hL : L.map decode = PositiveVerifierWire.support (serialize C)) :
    ((L.map decode).map WireRow.mass).sum = 1 := by
  rw [hL]
  apply (PositiveVerifierWire.normalized _ ?_ ?_).2
  · intro r hr
    obtain ⟨j, rfl⟩ := (mem_serialize C _).1 hr
    exact ⟨encodeRow_distinct C j, C.nonneg j⟩
  · change (((Encodable.sortedUniv J).map (encodeRow C)).map WireRow.mass).sum = 1
    rw [List.map_map, sum_sortedUniv]
    exact C.normalized

theorem source_weight (hL : L.map decode = PositiveVerifierWire.support (serialize C))
    (e : Equation V) (v : V) :
    (wireWeight (L.map decode) (encodeEquation e) (Encodable.encode v) : ℝ) =
      (ThreeVariableVerifierCore.game (sampler C)).questionWeight e v := by
  rw [hL, PositiveVerifierWire.wireWeight_eq _ _,
    VerifierWireFormat.wireWeight_eq, RationalVerifierCode.pairWeight_eq]
  intro r hr
  obtain ⟨j, rfl⟩ := (mem_serialize C _).1 hr
  exact C.nonneg j

def toX (e : Equation V) : Fin ((data L).nX + 1) :=
  if h : rowTag (encodeEquation e) ≤ (data L).nX then ⟨_, Nat.lt_succ_of_le h⟩ else 0

def toY (v : V) : Fin ((data L).nX + 1) :=
  if h : varTag (Encodable.encode v) ≤ (data L).nX then ⟨_, Nat.lt_succ_of_le h⟩ else 0

def fromX (e : Fin ((data L).nX + 1)) [Nonempty V] : Equation V :=
  Function.invFun (fun x : Equation V => rowTag (encodeEquation x)) e.val

def fromY (v : Fin ((data L).nX + 1)) [Nonempty V] : V :=
  Function.invFun (fun x : V => varTag (Encodable.encode x)) v.val

theorem key_encodeRow (j : J) : (encodeRow C j).key = encodeEquation (C.row j) := rfl

theorem key_of_source {r : EncodedRow} {j : J} (hj : encodeRow C j = decode r) :
    r.1 = encodeEquation (C.row j) := by
  have he : (decode r).key = r.1 := by cases r; rfl
  exact he.symm.trans ((congrArg WireRow.key hj).symm.trans (key_encodeRow C j))

theorem var_of_source {r : EncodedRow} {j : J} (hj : encodeRow C j = decode r) (i : Fin 3) :
    (decode r).atSlot i = Encodable.encode ((C.row j).1 i) := by
  rw [← hj, encodeRow_slot]

def pair_of_source [Nonempty V] (hL : L.map decode = PositiveVerifierWire.support (serialize C))
    (hN : ∀ r ∈ L, r.2.2.1 ≤ r.2.1) :
    LiveVerifierQuestionValue.LiveRelabel (ThreeVariableVerifierCore.game (sampler C)) (small L) := by
  classical
  let G := ThreeVariableVerifierCore.game (sampler C)
  have hI : Function.Injective (fun x : Equation V => rowTag (encodeEquation x)) :=
    rowTag_injective.comp encodeEquation_injective
  have hJ : Function.Injective (fun x : V => varTag (Encodable.encode x)) :=
    varTag_injective.comp Encodable.encode_injective
  have hS := source_normalized C L hL
  have fwd (e : Equation V) (v : V) (hp : 0 < G.questionWeight e v) :
      ∃ r ∈ L, ∃ j i, encodeRow C j = decode r ∧ e = C.row j ∧ v = (C.row j).1 i := by
    have hw := source_weight C L hL e v
    have hn : wireWeight (L.map decode) (encodeEquation e) (Encodable.encode v) ≠ 0 := by
      intro hz
      rw [hz, Rat.cast_zero] at hw
      exact hp.ne' hw.symm
    obtain ⟨r, hr, i, he, hv⟩ := exists_slot_of_wire_ne L _ _ hn
    obtain ⟨j, hj⟩ := source_mem C L hL hr
    exact ⟨r, hr, j, i, hj, encodeEquation_injective (he.symm.trans (key_of_source C hj)),
      Encodable.encode_injective (hv.symm.trans (var_of_source C hj i))⟩
  have rev (p q : Fin ((data L).nX + 1)) (h : 0 < (small L).questionWeight p q) :
      ∃ r ∈ L, ∃ j i, encodeRow C j = decode r ∧
        p.val = rowTag (encodeEquation (C.row j)) ∧
        q.val = varTag (Encodable.encode ((C.row j).1 i)) := by
    change 0 < (data L).game.μ p q at h
    have hTotal := normalized_total L hS hN
    have hne : 3 * commonDen L ≠ 0 := (Nat.mul_pos (by decide) (commonDen_pos L)).ne'
    rw [GameData.game_μ, hTotal, ite_eq_right (fun h => (hne h).elim)] at h
    have hpq : 0 < (data L).questionWeight p.val q.val := by
      have hd : (0 : ℝ) < (3 * commonDen L : ℕ) := by exact_mod_cast (Nat.mul_pos (by decide) (commonDen_pos L))
      exact_mod_cast (div_pos_iff_of_pos_right hd).mp h
    obtain ⟨r, hr, i, he, hv⟩ := exists_slot_of_raw_pos L _ _ hpq
    obtain ⟨j, hj⟩ := source_mem C L hL hr
    exact ⟨r, hr, j, i, hj, he.trans (congrArg rowTag (key_of_source C hj)),
      hv.trans (congrArg varTag (var_of_source C hj i))⟩
  have fTags (e : Equation V) (v : V) (hp : 0 < G.questionWeight e v) :
      (toX L e).val = rowTag (encodeEquation e) ∧ (toY L v).val = varTag (Encodable.encode v) := by
    obtain ⟨r, hr, j, i, hj, rfl, rfl⟩ := fwd e v hp
    obtain ⟨h₁, h₂⟩ := slot_names_bound L hr i
    rw [key_of_source C hj] at h₁
    rw [var_of_source C hj i] at h₂
    simp only [toX, dite_eq_left h₁, toY, dite_eq_left h₂, and_self]
  have rTags (p q : Fin ((data L).nX + 1)) (h : 0 < (small L).questionWeight p q) :
      p.val = rowTag (encodeEquation (fromX (V := V) L p)) ∧ q.val = varTag (Encodable.encode (fromY (V := V) L q)) := by
    obtain ⟨r, _, j, i, _, he, hv⟩ := rev p q h
    unfold fromX fromY
    rw [he, hv, Function.leftInverse_invFun hI, Function.leftInverse_invFun hJ]
    exact ⟨rfl, rfl⟩
  refine ⟨toX L, toY L, (fun p => fromX (V := V) L p), (fun q => fromY (V := V) L q),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro e v h
    obtain ⟨he, hv⟩ := fTags e v h
    unfold fromX fromY
    rw [he, hv, Function.leftInverse_invFun hI, Function.leftInverse_invFun hJ]
    exact ⟨rfl, rfl⟩
  · intro p q h
    obtain ⟨he, hv⟩ := rTags p q h
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · simp only [toX, dite_eq_left (he ▸ Nat.lt_succ_iff.mp p.isLt), he]
    · simp only [toY, dite_eq_left (hv ▸ Nat.lt_succ_iff.mp q.isLt), hv]
  · intro e v h
    obtain ⟨he, hv⟩ := fTags e v h
    exact (encoded_pair_probability L hS hN _ _ _ _ he hv).trans (source_weight C L hL e v)
  · intro p q h
    obtain ⟨he, hv⟩ := rTags p q h
    exact ((encoded_pair_probability L hS hN _ _ _ _ he hv).trans
      (source_weight C L hL (fromX (V := V) L p) (fromY (V := V) L q))).symm
  · intro e v h a b
    obtain ⟨r, hr, j, i, hj, rfl, rfl⟩ := fwd e v h
    obtain ⟨he, hv⟩ := fTags (C.row j) ((C.row j).1 i) h
    have hi : Function.Injective (decode r).atSlot := hj ▸ encodeRow_distinct C j
    change (data L).game.D _ _ _ _ =
      ThreeVariableVerifierCore.accept (C.row j) ((C.row j).1 i) a b
    refine (encoded_slot_predicate L r hr hi i _ _
      (he.trans (congrArg rowTag (key_of_source C hj).symm))
      (hv.trans (congrArg varTag (var_of_source C hj i).symm)) (encodeA a) (encodeB b)).trans ?_
    rw [allow_eq_verifier_accept r hi i (encodeA a).isLt (encodeB_lt b),
      decode_encodeA, encodeB_read]
    rw [ThreeVariableVerifierCore.accept_slot_eq _ hi i,
      ThreeVariableVerifierCore.accept_slot_eq _ (C.distinct j) i]
    rw [← hj]
    rfl

theorem value_eq [Nonempty V] (hL : L.map decode = PositiveVerifierWire.support (serialize C))
    (hN : ∀ r ∈ L, r.2.2.1 ≤ r.2.1) :
    MIPRE.quantumValue (data L).game =
      entangledValue (ThreeVariableVerifierCore.game (sampler C)) :=
  (raw_value_small L).trans ((LiveVerifierQuestionValue.value_eq (pair_of_source C L hL hN)).symm)

end Papers.LowTotalDegree.BCSHalting.VidickSerializedValue
