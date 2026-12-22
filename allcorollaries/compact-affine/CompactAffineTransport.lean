import Papers.LowTotalDegree.BCSHalting.BaseAffineData
import Papers.LowTotalDegree.BCSHalting.RepetitionIntegration
import Mathlib.Tactic

/-! Compact width-three affine transport for the revised explicit compiler.
The type X is the type of row occurrences, not the image of row contents. -/

namespace HaltingLCS.CompactAffineTransport

open Papers.LowTotalDegree.BCSHalting
open QuantumParallelRepetition
open scoped BigOperators

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
variable (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3)

/-- Sort the three variable names inside each row while keeping the
row occurrence type X exactly unchanged. -/
def slot (x : X) : Fin 3 ↪o V := (D.support x).orderEmbOfFin (h₃ x)

omit [Fintype X] [Fintype V] [Nonempty X] in
theorem slot_mem (x : X) (i : Fin 3) : slot D h₃ x i ∈ D.support x :=
  Finset.orderEmbOfFin_mem _ _ _

omit [Fintype X] [Fintype V] [Nonempty X] in
theorem pivot_eq_last (x : X) : BaseAffineData.pivot D x = slot D h₃ x 2 := by
  symm
  exact Finset.orderEmbOfFin_last (h₃ x) (by decide : 0 < 3)

include h₃ in
theorem width_eq (x : X) : (BaseAffineData.data D).width x = 2 := by
  change (BaseAffineData.free D x).card = 2
  rw [BaseAffineData.free, Finset.card_erase_of_mem (BaseAffineData.pivot_mem D x), h₃]

def intoTriple (i : Fin 2) : Fin 3 := Fin.castLE (by decide) i

/-- After erasing the maximum from the three sorted names, the order
embedding of the remaining names lists exactly slots zero and one. -/
theorem freeColumns_eq (x : X) (i : Fin 2) :
    (BaseAffineData.var D x (Fin.cast (width_eq D h₃ x).symm i)).val =
      slot D h₃ x (intoTriple i) := by
  let e := Finset.orderEmbOfFin (BaseAffineData.free D x) (width_eq D h₃ x)
  let f (j : Fin 2) : V := slot D h₃ x (intoTriple j)
  have hmem (j : Fin 2) : f j ∈ BaseAffineData.free D x := by
    apply Finset.mem_erase.mpr
    refine ⟨?_, slot_mem D h₃ x _⟩
    rw [pivot_eq_last D h₃ x]
    exact ne_of_lt ((slot D h₃ x).strictMono (show intoTriple j < 2 from j.isLt))
  have hmono : StrictMono f := by
    intro a b hab
    exact (slot D h₃ x).strictMono (show intoTriple a < intoTriple b from hab)
  have hfe : f = e := Finset.orderEmbOfFin_unique (width_eq D h₃ x) hmem hmono
  change ((BaseAffineData.free D x).orderEmbOfFin rfl)
      (Fin.cast (width_eq D h₃ x).symm i) = f i
  rw [hfe]
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl

/-- At a supported incidence with known sorted slot, the affine coefficient is
one for its own free bit and is one in both columns for the parity slot. -/
theorem compact_linear_at_slot (x : X) (s : Fin 3) (i : Fin 2) :
    (BaseAffineData.data D).linear x (slot D h₃ x s) 0
      (Fin.cast (width_eq D h₃ x).symm i) =
      if s = 2 ∨ intoTriple i = s then 1 else 0 := by
  change (if slot D h₃ x s = BaseAffineData.pivot D x ∨
    (BaseAffineData.var D x (Fin.cast (width_eq D h₃ x).symm i)).val =
      slot D h₃ x s then 1 else 0) = _
  rw [pivot_eq_last D h₃ x, freeColumns_eq D h₃ x]
  simp only [(slot D h₃ x).injective.eq_iff]

/-- Only the omitted parity slot has a nonzero possible offset. -/
theorem compact_offset_at_slot (x : X) (s : Fin 3) :
    (BaseAffineData.data D).offset x (slot D h₃ x s) 0 =
      if s = 2 then BaseAffineData.ofBool (D.rhs x) else 0 := by
  change (if slot D h₃ x s = BaseAffineData.pivot D x then
    BaseAffineData.ofBool (D.rhs x) else 0) = _
  rw [pivot_eq_last D h₃ x]
  simp only [(slot D h₃ x).injective.eq_iff]

omit [Fintype X] [Fintype V] [Nonempty X] in
theorem unique_slot_of_supported (x : X) {y : V} (hy : y ∈ D.support x) :
    ∃! s : Fin 3, slot D h₃ x s = y := by
  have h : y ∈ Set.range (slot D h₃ x) := by
    rw [slot, Finset.range_orderEmbOfFin]
    exact hy
  obtain ⟨s, hs⟩ := h
  exact ⟨s, hs, fun j hj => (slot D h₃ x).injective (hj.trans hs.symm)⟩

theorem mass_at_slot (x : X) (s : Fin 3) :
    ((BaseAffineData.data D).weight x (slot D h₃ x s) : ℝ) =
      ((Fintype.card X : ℝ) * 3)⁻¹ := by
  change (BaseGame.mass D x (slot D h₃ x s) : ℝ) = _
  rw [BaseGame.mass_real]
  simp [slot_mem D h₃ x s, h₃ x]

include h₃ in
theorem width_le (x : X) : (BaseAffineData.data D).width x ≤ 2 :=
  (width_eq D h₃ x).le

/-- Exactly four Alice answers and two Bob answers; no padding by the
total number of variables appears in the game's type. -/
def compact : Game X V (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) :=
  AffineGameReuse.asGame (BaseAffineData.data D) (width_le D h₃)

/-- This is the exact two-free-bit projection used by the executable
comparison encoder, in the field-valued compact game. -/
def requiredBit (rhs : Bool) (s : Fin 3) (a : Fin 2 → ZMod 2) : ZMod 2 :=
  if s = 0 then a 0 else if s = 1 then a 1 else a 0 + a 1 + BaseAffineData.ofBool rhs

theorem signedAnswer_at_slot (x : X) (s : Fin 3) (a : Fin 2 → ZMod 2) :
    (BaseAffineData.data D).signedAnswer x (slot D h₃ x s)
      (AffineGameReuse.restrictBits (width_le D h₃ x) a) 0 =
      requiredBit (D.rhs x) s a := by
  let f (j : Fin ((BaseAffineData.data D).width x)) :=
    (BaseAffineData.data D).linear x (slot D h₃ x s) 0 j *
      AffineGameReuse.restrictBits (width_le D h₃ x) a j
  have hs : (∑ j, f j) =
      ∑ i : Fin 2, (if s = 2 ∨ intoTriple i = s then 1 else 0) * a i := by
    let e : Fin 2 ≃ Fin ((BaseAffineData.data D).width x) :=
      finCongr (width_eq D h₃ x).symm
    symm
    apply Fintype.sum_equiv e
    intro i
    change _ = f (Fin.cast (width_eq D h₃ x).symm i)
    unfold f
    rw [compact_linear_at_slot D h₃ x s i]
    congr 1
  change (∑ j, f j) + (BaseAffineData.data D).offset x (slot D h₃ x s) 0 = _
  rw [hs, compact_offset_at_slot D h₃ x s, Fin.sum_univ_two]
  fin_cases s <;> simp [requiredBit, intoTriple]

theorem accept_at_slot (x : X) (s : Fin 3) (a : Fin 2 → ZMod 2) (b : Fin 1 → ZMod 2) :
    (compact D h₃).predicate x (slot D h₃ x s) a b = true ↔
      b 0 = requiredBit (D.rhs x) s a := by
  unfold compact
  rw [AffineGameReuse.asGame_predicate]
  constructor
  · intro h
    simpa only [signedAnswer_at_slot D h₃] using h 0
  · intro h i
    rw [Subsingleton.elim i 0, signedAnswer_at_slot D h₃]
    exact h

theorem answer_card :
    Fintype.card (Fin 2 → ZMod 2) * Fintype.card (Fin 1 → ZMod 2) = 8 := by
  simp [ZMod.card]

theorem compact_value_eq : entangledValue (compact D h₃) = entangledValue (BaseGame.game D) :=
  (BaseAffineData.entangledValue_eq D (width_le D h₃)).symm

include h₃ in
theorem repeated_width_eq (k : ℕ) (xs : Fin k → X) :
    (RepeatedAffineData.data (BaseAffineData.data D) k).width xs = 2 * k := by
  change RepeatedAffineData.width (BaseAffineData.data D) xs = _
  rw [RepeatedAffineData.width_eq]
  calc
    _ = ∑ _i : Fin k, 2 := Finset.sum_congr rfl (fun i _ => width_eq D h₃ (xs i))
    _ = _ := by simp [Nat.mul_comm]

include h₃ in
theorem repeated_width_le {k : ℕ} (xs : Fin k → X) :
    (RepeatedAffineData.data (BaseAffineData.data D) k).width xs ≤ 2 * k :=
  (repeated_width_eq D h₃ k xs).le

def repeatedCompact (k : ℕ) :
    Game (Fin k → X) (Fin k → V) (Fin (2 * k) → ZMod 2) (Fin k → ZMod 2) :=
  AffineGameReuse.asGame (RepeatedAffineData.data (BaseAffineData.data D) k)
    (repeated_width_le D h₃)

theorem repeatedCompact_value_eq (k : ℕ) :
    entangledValue (repeatedCompact D h₃ k) = entangledValue ((compact D h₃).repeat k) :=
  RepeatedAffineData.entangledValue_eq _ (width_le D h₃) (repeated_width_le D h₃)

/-- Column j of the ith width-two block has wire index 2i+j, not a
transposed or reversed numbering of the two bits. -/
def flatColumn {k : ℕ} (xs : Fin k → X) (i : Fin k) (j : Fin 2) :
    Fin (RepeatedAffineData.width (BaseAffineData.data D) xs) :=
  (RepeatedAffineData.column (BaseAffineData.data D) xs).symm
    ⟨i, Fin.cast (width_eq D h₃ (xs i)).symm j⟩

theorem flatColumn_index {k : ℕ} (xs : Fin k → X) (i : Fin k) (j : Fin 2) :
    (flatColumn D h₃ xs i j).val = 2 * i.val + j.val := by
  change (finSigmaFinEquiv (n := fun t => (BaseAffineData.data D).width (xs t))
    ⟨i, Fin.cast (width_eq D h₃ (xs i)).symm j⟩ : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  have hs :
      (∑ t : Fin i.val, (BaseAffineData.data D).width (xs (Fin.castLE i.isLt.le t))) =
        ∑ _t : Fin i.val, 2 :=
    Finset.sum_congr rfl (fun t _ => width_eq D h₃ (xs (Fin.castLE i.isLt.le t)))
  rw [hs]
  simp [Nat.mul_comm]

theorem repeated_linear_at_slot {k : ℕ} (xs : Fin k → X) (ss : Fin k → Fin 3)
    (i c : Fin k) (j : Fin 2) :
    (RepeatedAffineData.data (BaseAffineData.data D) k).linear xs
        (fun t => slot D h₃ (xs t) (ss t)) i (flatColumn D h₃ xs c j) =
      if c = i then (if ss i = 2 ∨ intoTriple j = ss i then 1 else 0) else 0 := by
  change RepeatedAffineData.matrixColumn (BaseAffineData.data D) xs
    (fun t => slot D h₃ (xs t) (ss t)) i
    ((RepeatedAffineData.column (BaseAffineData.data D) xs) (flatColumn D h₃ xs c j)) = _
  simp only [flatColumn, Equiv.apply_symm_apply]
  by_cases h : c = i
  · subst c
    simpa [RepeatedAffineData.matrixColumn] using compact_linear_at_slot D h₃ (xs i) (ss i) j
  · simp [RepeatedAffineData.matrixColumn, h]

theorem repeated_offset_at_slot {k : ℕ} (xs : Fin k → X) (ss : Fin k → Fin 3) (i : Fin k) :
    (RepeatedAffineData.data (BaseAffineData.data D) k).offset xs
      (fun t => slot D h₃ (xs t) (ss t)) i =
      if ss i = 2 then BaseAffineData.ofBool (D.rhs (xs i)) else 0 :=
  compact_offset_at_slot D h₃ (xs i) (ss i)

theorem repeated_mass_at_slots {k : ℕ} (xs : Fin k → X) (ss : Fin k → Fin 3) :
    (repeatedCompact D h₃ k).questionWeight xs (fun i => slot D h₃ (xs i) (ss i)) =
      (((Fintype.card X : ℝ) * 3)⁻¹) ^ k := by
  have hw := congrFun₂
    (RepeatedAffineData.questionWeight_eq (BaseAffineData.data D) (width_le D h₃)
      (repeated_width_le D h₃)) xs (fun i => slot D h₃ (xs i) (ss i))
  unfold repeatedCompact
  rw [hw, Game.repeat_questionWeight]
  change (∏ i : Fin k, ((BaseAffineData.data D).weight (xs i) (slot D h₃ (xs i) (ss i)) : ℝ)) = _
  simp [mass_at_slot D h₃]

/-- The precise statement proved in the prior archive by
`RepetitionIntegration.exists_uniform_count_sound`. Keeping it an explicit
premise here permits the compact transport to replay independently of
the archived 71,000-line repetition proof. CompactAffineFixed imports
that proof and discharges this premise directly. -/
def GeneralRepetition : Prop :=
  ∃ C : ℚ, 0 < (C : ℝ) ∧ (C : ℝ) ≤ 1 / 2 ∧
    ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B],
      Nonempty A → Nonempty B → ∀ (G : Game X Y A B) (g : ℚ),
      0 < (g : ℝ) → (g : ℝ) ≤ 1 - entangledValue G →
      entangledValue (G.repeat (RepetitionGapArithmetic.count C g
        (Fintype.card A * Fintype.card B))) < 1 / 1000000

/-- One positive integer works for every width-three input, from any fixed
positive rational weakening g of the absolute base-game gap. -/
theorem fixed_repetition_of_amplification (hrep : GeneralRepetition)
    (g : ℚ) (hg : 0 < g) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3),
        (g : ℝ) ≤ 1 - entangledValue (BaseGame.game D) →
          entangledValue (repeatedCompact D h₃ k) < 1 / 1000000 := by
  obtain ⟨C, hC, _, hs⟩ := hrep
  have hC' : 0 < C := by exact_mod_cast hC
  let k := RepetitionGapArithmetic.count C g 8
  refine ⟨k, (RepetitionGapArithmetic.count_spec C g 8 hC' hg (by decide)).1, ?_⟩
  intro X V _ _ _ _ D h₃ hgap
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hgap' : (g : ℝ) ≤ 1 - entangledValue (compact D h₃) := by
    rwa [compact_value_eq]
  have h := hs ⟨fun _ => 0⟩ ⟨fun _ => 0⟩ (compact D h₃) g hg' hgap'
  rw [answer_card] at h
  rw [repeatedCompact_value_eq]
  exact h

/-- The new gap theorem may provide an unknown positive real gap.
A single rational weakening is chosen before any input is inspected. -/
theorem fixed_repetition_of_real_gap_of_amplification (hrep : GeneralRepetition)
    (g : ℝ) (hg : 0 < g) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3),
        g ≤ 1 - entangledValue (BaseGame.game D) →
          entangledValue (repeatedCompact D h₃ k) < 1 / 1000000 := by
  obtain ⟨q, hq, hqg⟩ := exists_rat_btwn hg
  have hq' : 0 < q := by exact_mod_cast hq
  obtain ⟨k, hk, hs⟩ := fixed_repetition_of_amplification hrep q hq'
  refine ⟨k, hk, ?_⟩
  intro X V _ _ _ _ D h₃ hgap
  exact hs D h₃ (hqg.le.trans hgap)

end HaltingLCS.CompactAffineTransport

#print axioms HaltingLCS.CompactAffineTransport.compact_linear_at_slot
#print axioms HaltingLCS.CompactAffineTransport.compact_offset_at_slot
#print axioms HaltingLCS.CompactAffineTransport.compact_value_eq
#print axioms HaltingLCS.CompactAffineTransport.repeatedCompact_value_eq
#print axioms HaltingLCS.CompactAffineTransport.fixed_repetition_of_amplification
#print axioms HaltingLCS.CompactAffineTransport.flatColumn_index
#print axioms HaltingLCS.CompactAffineTransport.repeated_linear_at_slot
#print axioms HaltingLCS.CompactAffineTransport.repeated_mass_at_slots
#print axioms HaltingLCS.CompactAffineTransport.accept_at_slot
#print axioms HaltingLCS.CompactAffineTransport.fixed_repetition_of_real_gap_of_amplification
