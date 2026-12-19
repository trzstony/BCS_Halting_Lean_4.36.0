module

public import MIPRE.Foundations.ValueApprox.RE
public import Papers.LowTotalDegree.BCSHalting.TaggedRawVerifierWeights
public import Papers.LowTotalDegree.BCSHalting.NumericWireCode
public import VidickGameValueBridge
import Mathlib.Tactic

/-! Literal natural-weight descriptions, using disjoint question tags
and rejecting every answer outside its role's finite alphabet. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.VidickTaggedData

open TaggedRawVerifierWeights VerifierWireFormat SampledComparisonGame PrimitiveGaussianCodes
open QuantumParallelRepetition
open ThreeVariableVerifierCore (Equation)
open HaltingGameValue (GameData)
open scoped BigOperators

def repack (r : NumericWireCode.RowCode) : EncodedRow :=
  ((r.1, r.2.1, r.2.2.1, r.2.2.2.1), r.2.2.2.2)

theorem decode_repack (r : NumericWireCode.RowCode) :
    decode (repack r) = NumericWireCode.realize r := rfl

def slotCode (d : ℕ) (r : EncodedRow) (i : Fin 3) : ℕ × ℕ × ℕ :=
  (rowTag r.1, varTag ((decode r).atSlot i), scaledMass d r.2)

def slots (d : ℕ) (r : EncodedRow) : List (ℕ × ℕ × ℕ) :=
  [slotCode d r 0, slotCode d r 1, slotCode d r 2]

def weightList (d : ℕ) (L : List EncodedRow) : List (ℕ × ℕ × ℕ) :=
  L.flatMap (slots d)

def decodeA (a : ℕ) : Answer := (a % 2 = 1, a / 2 % 2 = 1, a / 4 % 2 = 1)

def allow (r : EncodedRow) (i : Fin 3) (a b : ℕ) : Bool :=
  decide (a < 8 ∧ b < 2 ∧ parity3 (decodeA a) = (decode r).rhs ∧
    responseAtSlot (decodeA a) i = (b = 1))

def rowAcc (r : EncodedRow) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.ofFn fun i : Fin 3 =>
    ((List.range 8).flatMap fun a => (List.range 2).filterMap fun b =>
      if allow r i a b then some (rowTag r.1, varTag ((decode r).atSlot i), a, b) else none)).flatten

def data (L : List EncodedRow) : GameData :=
  let W := weightList (commonDen L) L
  ⟨(W.map fun u => max u.1 u.2.1).foldr max 0, 7, W, L.flatMap rowAcc⟩

def flatWeight (W : List (ℕ × ℕ × ℕ)) (p q : ℕ) : ℕ :=
  ((W.filter (fun t => decide (t.1 = p ∧ t.2.1 = q))).map fun t => t.2.2).sum

theorem flatWeight_cons (u : ℕ × ℕ × ℕ) (W : List (ℕ × ℕ × ℕ)) (p q : ℕ) :
    flatWeight (u :: W) p q =
      (if u.1 = p ∧ u.2.1 = q then u.2.2 else 0) + flatWeight W p q := by
  unfold flatWeight
  by_cases h : u.1 = p ∧ u.2.1 = q <;> simp [h]

theorem flatWeight_append (L W : List (ℕ × ℕ × ℕ)) (p q : ℕ) :
    flatWeight (L ++ W) p q = flatWeight L p q + flatWeight W p q := by
  simp [flatWeight, List.filter_append, List.map_append, List.sum_append]

theorem flatWeight_slots (d : ℕ) (r : EncodedRow) (p q : ℕ) :
    flatWeight (slots d r) p q = rowWeight d r p q := by
  simp only [slots, flatWeight_cons, slotCode, rowWeight, Fin.sum_univ_succ,
    Finset.sum_empty, Finset.univ_eq_empty, Nat.add_zero]
  rfl

theorem questionWeight_exact (L : List EncodedRow) (p q : ℕ) :
    (data L).questionWeight p q = weight (commonDen L) L p q := by
  change flatWeight (weightList (commonDen L) L) p q = _
  generalize commonDen L = d
  induction L with
  | nil => rfl
  | cons r t ih =>
    change flatWeight (slots d r ++ weightList d t) p q = rowWeight d r p q + weight d t p q
    rw [flatWeight_append, flatWeight_slots, ih]

theorem questionWeight_diagonal (L : List EncodedRow) (p : ℕ) :
    (data L).questionWeight p p = 0 := by
  rw [questionWeight_exact, weight_diagonal]

theorem flatWeight_sums (W : List (ℕ × ℕ × ℕ)) (N : ℕ)
    (hW : ∀ t ∈ W, t.1 < N ∧ t.2.1 < N) :
    (∑ p : Fin N, ∑ q : Fin N, flatWeight W p.val q.val) =
      (W.map fun t => t.2.2).sum := by
  induction W with
  | nil => simp [flatWeight]
  | cons u W ih =>
    have hu := hW u List.mem_cons_self
    have hTail := ih (fun t ht => hW t (List.mem_cons_of_mem _ ht))
    simp only [flatWeight_cons, Finset.sum_add_distrib, List.map_cons, List.sum_cons, hTail]
    congr 1
    rw [Finset.sum_eq_single (⟨u.1, hu.1⟩ : Fin N)]
    · rw [Finset.sum_eq_single (⟨u.2.1, hu.2⟩ : Fin N)]
      · simp
      · intro q _ hq
        exact ite_eq_right fun h => hq (Fin.ext h.2.symm)
      · simp
    · intro p _ hp
      exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hp (Fin.ext h.1.symm)
    · simp

theorem coordinate_bound (W : List (ℕ × ℕ × ℕ)) {u : ℕ × ℕ × ℕ} (hu : u ∈ W) :
    max u.1 u.2.1 ≤ (W.map fun t => max t.1 t.2.1).foldr max 0 := by
  induction W with
  | nil => simp at hu
  | cons w W ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hu with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem data_totalWeight (L : List EncodedRow) :
    (data L).totalWeight = ((weightList (commonDen L) L).map fun t => t.2.2).sum := by
  let W := weightList (commonDen L) L
  let N := (W.map fun t => max t.1 t.2.1).foldr max 0
  change (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), flatWeight W p.val q.val) = _
  refine flatWeight_sums W (N + 1) fun u hu => ?_
  have h := coordinate_bound W hu
  exact ⟨(le_max_left _ _).trans_lt (Nat.lt_succ_of_le h),
    (le_max_right _ _).trans_lt (Nat.lt_succ_of_le h)⟩

theorem weightList_total (d : ℕ) (L : List EncodedRow)
    (hd : ∀ r ∈ L, denominator r.2 ∣ d) (hL : ∀ r ∈ L, r.2.2.1 ≤ r.2.1) :
    ((((weightList d L).map fun t => t.2.2).sum : ℕ) : ℚ) =
      (3 * d : ℚ) * ((L.map fun r => ratValue r.2).sum) := by
  induction L with
  | nil => simp [weightList]
  | cons r L ih =>
    have h := cast_scaledMass d r.2 (hd r List.mem_cons_self) (hL r List.mem_cons_self)
    have hL' := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
      (fun a ha => hL a (List.mem_cons_of_mem _ ha))
    change ((((slots d r ++ weightList d L).map fun t => t.2.2).sum : ℕ) : ℚ) = _
    rw [List.map_append, List.sum_append, Nat.cast_add, hL', List.map_cons, List.sum_cons, mul_add]
    simp only [slots, slotCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.cast_add, h]
    ring

theorem normalized_total (L : List EncodedRow)
    (hs : ((L.map decode).map WireRow.mass).sum = 1)
    (hL : ∀ r ∈ L, r.2.2.1 ≤ r.2.1) : (data L).totalWeight = 3 * commonDen L := by
  rw [data_totalWeight]
  have h := weightList_total (commonDen L) L (fun _ => denominator_dvd L) hL
  rw [List.map_map] at hs
  have hs' : (L.map fun r => ratValue r.2).sum = 1 := hs
  rw [hs', mul_one] at h
  exact_mod_cast h

theorem encoded_pair_probability (L : List EncodedRow)
    (hs : ((L.map decode).map WireRow.mass).sum = 1)
    (hL : ∀ r ∈ L, r.2.2.1 ≤ r.2.1)
    (p q : Fin ((data L).nX + 1)) (e : EquationKey) (v : ℕ)
    (hp : p.val = rowTag e) (hq : q.val = varTag v) :
    (data L).game.μ p q = (wireWeight (L.map decode) e v : ℝ) := by
  have hN : 3 * commonDen L ≠ 0 := (Nat.mul_pos (by decide) (commonDen_pos L)).ne'
  rw [GameData.game_μ, normalized_total L hs hL, ite_eq_right (fun h => (hN h).elim), questionWeight_exact, hp, hq]
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, Nat.cast_mul,
    Nat.cast_ofNat] using
    congrArg (fun z : ℚ => (z : ℝ)) (normalized_weight_at L e v hL)

theorem acc_tagged_pair (L : List EncodedRow) (p q a b : ℕ)
    (h : (p, q, a, b) ∈ (data L).acc) :
    ∃ e v, p = rowTag e ∧ q = varTag v := by
  change (p, q, a, b) ∈ L.flatMap rowAcc at h
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h
  unfold rowAcc at hr
  obtain ⟨s, hs, ht⟩ := List.mem_flatten.mp hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  obtain ⟨a', _, ha'⟩ := List.mem_flatMap.mp ht
  obtain ⟨b', _, hb'⟩ := List.mem_filterMap.mp ha'
  split at hb'
  · cases hb'
    exact ⟨r.1, (decode r).atSlot i, rfl, rfl⟩
  · contradiction

theorem mem_acc_iff (L : List EncodedRow) (p q a b : ℕ) :
    (p, q, a, b) ∈ (data L).acc ↔
      ∃ r ∈ L, ∃ i : Fin 3, p = rowTag r.1 ∧ q = varTag ((decode r).atSlot i) ∧
        allow r i a b = true := by
  change (p, q, a, b) ∈ L.flatMap rowAcc ↔ _
  constructor
  · intro h
    obtain ⟨r, hL, hr⟩ := List.mem_flatMap.mp h
    unfold rowAcc at hr
    obtain ⟨s, hs, ht⟩ := List.mem_flatten.mp hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨a', _, ha'⟩ := List.mem_flatMap.mp ht
    obtain ⟨b', _, hb'⟩ := List.mem_filterMap.mp ha'
    split at hb'
    · rename_i hAllow
      cases hb'
      exact ⟨r, hL, i, rfl, rfl, hAllow⟩
    · contradiction
  · rintro ⟨r, hL, i, rfl, rfl, hAllow⟩
    refine List.mem_flatMap.mpr ⟨r, hL, ?_⟩
    apply List.mem_flatten.mpr
    refine ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    have hBounds := (of_decide_eq_true hAllow)
    refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr hBounds.1, ?_⟩
    refine List.mem_filterMap.mpr ⟨b, List.mem_range.mpr hBounds.2.1, ?_⟩
    simp [hAllow]

theorem tagged_game_predicate (L : List EncodedRow) (p q : Fin ((data L).nX + 1))
    (a b : Fin ((data L).nA + 1)) :
    (data L).game.D p q a b = decide ((p.val, q.val, a.val, b.val) ∈ (data L).acc) := by
  rw [GameData.game_D]
  split
  · rename_i h
    apply Eq.symm
    apply decide_eq_false
    intro hAcc
    obtain ⟨e, v, he, hv⟩ := acc_tagged_pair L _ _ _ _ hAcc
    exact rowTag_ne_varTag e v (he.symm.trans ((congrArg Fin.val h.1).trans hv))
  · rfl

theorem key_slots {r s : EncodedRow} (h : r.1 = s.1) :
    (decode r).atSlot = (decode s).atSlot := by
  rcases r with ⟨r, mr⟩
  rcases s with ⟨s, ms⟩
  change r = s at h
  subst s
  rfl

theorem key_allow {r s : EncodedRow} (h : r.1 = s.1) (i : Fin 3) (a b : ℕ) :
    allow r i a b = allow s i a b := by
  rcases r with ⟨r, mr⟩
  rcases s with ⟨s, ms⟩
  change r = s at h
  subst s
  rfl

theorem encoded_slot_predicate (L : List EncodedRow) (r : EncodedRow) (hr : r ∈ L)
    (hi : Function.Injective (decode r).atSlot) (i : Fin 3)
    (p q : Fin ((data L).nX + 1)) (hp : p.val = rowTag r.1)
    (hq : q.val = varTag ((decode r).atSlot i))
    (a b : Fin ((data L).nA + 1)) :
    (data L).game.D p q a b = allow r i a.val b.val := by
  rw [tagged_game_predicate]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, mem_acc_iff]
  constructor
  · rintro ⟨s, _, j, hp', hq', ha⟩
    have he := rowTag_injective (hp'.symm.trans hp)
    have hv := varTag_injective (hq'.symm.trans hq)
    have hj := hi ((congrFun (key_slots he) j).symm.trans hv)
    subst j
    exact (key_allow he i a.val b.val) ▸ ha
  · exact fun ha => ⟨r, hr, i, hp, hq, ha⟩

theorem allow_eq_verifier_accept (r : EncodedRow) (hi : Function.Injective (decode r).atSlot)
    (i : Fin 3) {a b : ℕ} (ha : a < 8) (hb : b < 2) :
    allow r i a b = ThreeVariableVerifierCore.accept
      ((decode r).atSlot, (decode r).rhs) ((decode r).atSlot i) (decodeA a) (decide (b = 1)) := by
  rw [ThreeVariableVerifierCore.accept_slot_eq _ hi i]
  cases h : responseAtSlot (decodeA a) i <;> by_cases he : b = 1 <;>
    simp [allow, ha, hb, h, he]

theorem semidecides_of_exact_description {α : Type} [Primcodable α]
    (D : α → GameData) (hD : Computable D) (f : α → ℝ)
    (hexact : ∀ x, MIPRE.quantumValue (D x).game = f x) :
    REPred fun x => (19 : ℝ) / 20 < f x := by
  have h : REPred (fun x => (19 : ℝ) / 20 < MIPRE.quantumValue (D x).game) := by
    have h := Partrec.comp MIPRE.ValueApprox.rePred_lt_quantumValue
      (hD.pair (Computable.const ((19, 20) : ℕ × ℕ)))
    simpa only [REPred, Nat.cast_ofNat] using h
  apply h.of_eq
  intro x
  rw [hexact]

theorem promise_semidecider_of_exact_description {α : Type} [Primcodable α]
    (D : α → GameData) (hD : Computable D) (f : α → ℝ) (yes no : α → Prop)
    (hexact : ∀ x, MIPRE.quantumValue (D x).game = f x)
    (hy : ∀ x, yes x → f x = 1) (hn : ∀ x, no x → f x ≤ 914 / 1000) :
    ∃ accepts : α → Prop, REPred accepts ∧ (∀ x, yes x → accepts x) ∧ (∀ x, no x → ¬ accepts x) := by
  refine ⟨fun x => (19 : ℝ) / 20 < f x, semidecides_of_exact_description D hD f hexact, ?_, ?_⟩
  · intro x hx
    rw [hy x hx]
    norm_num
  · intro x hx ha
    linarith only [hn x hx, ha]

end Papers.LowTotalDegree.BCSHalting.VidickTaggedData
