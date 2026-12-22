import OrderedEmitNames
import FiberUniformLaw
import SupportedQuestionTransport
import CompactAffineFinal
import Mathlib.Tactic

/-! The explicit emitted-list comparison game and the abstract comparison
fiber have identical unrestricted value. Bob's finite typed names encode
injectively as the actual displayed symbols; the row occurrence count
and the uniform incidence experiment are literal. -/

namespace HaltingLCS.OrderedEmitValue

open ExplicitCompiler EmitterIndices CompactAffineTransport
open OrderedEmitNames ConcreteBaseLayout FiberUniformLaw WireSupportBridge
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open ComparisonOperatorCauchy ComparisonRowSampling SampledComparisonGame
open scoped BigOperators

variable (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B) (hsort : Sorted rows)
variable [hne : Nonempty (Fin rows.size)] (k : ℕ)

omit hne in
include hsort in
private theorem rowDistinct (j : ℕ) (hj : j < rows.size) :
    (rows.getD j default).Distinct := by
  have hh := hsort ⟨j, hj⟩
  exact ⟨ne_of_lt hh.1, ne_of_lt (hh.1.trans hh.2), ne_of_lt hh.2⟩

noncomputable def indexEquiv :
    Fin (emit rows k).length ≃ InputIndex rows k :=
  (occurrenceEquiv rows k (rowDistinct rows hsort)).trans
    (emittedEquiv rows k (rowDistinct rows hsort)).symm

omit hne in
private theorem row_eq_list_entry (i : Fin (emit rows k).length) :
    let a := indexEquiv rows hsort k i
    comparisonRow rows (incidenceList a.1) a.2.1.val a.2.2.val = (emit rows k)[i.val] := by
  exact congrArg Subtype.val
    ((emittedEquiv rows k (rowDistinct rows hsort)).apply_symm_apply
      ((occurrenceEquiv rows k (rowDistinct rows hsort)) i))

noncomputable def publicRow : Fin (emit rows k).length ↪ TypedRow rows.size B k :=
  (indexEquiv rows hsort k).toEmbedding.trans
    ⟨typedRow rows B hfit, typedRow_injective rows B hfit hsort⟩

noncomputable def sampleMap :
    (Fin 3 × Fin (emit rows k).length) ↪
      PositionedRow (Fin k → Fin rows.size) (Fin k → Fin B) (ZMod 2) (2 * k) k :=
  ⟨fun a => (a.1, publicRow rows B hfit hsort k a.2), by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ ((publicRow rows B hfit hsort k).injective h₂)⟩

private abbrev D := RepeatedAffineData.data (BaseAffineData.data (layout rows B hfit hsort)) k

theorem sampleMap_complete
    (a : PositionedRow (Fin k → Fin rows.size) (Fin k → Fin B) (ZMod 2) (2 * k) k)
    (ha : 0 < ComparisonFiberGame.mass (D rows B hfit hsort k) a) :
    a ∈ Set.range (sampleMap rows B hfit hsort k) := by
  obtain ⟨r, hr⟩ := in_range_of_positive_mass (layout rows B hfit hsort)
    (layout_width rows B hfit hsort) a ha
  have hq : ∀ j, a.2.1.2 j ∈ (layout rows B hfit hsort).support (a.2.1.1 j) := by
    rw [← hr]
    intro j
    exact (incidencePair (layout rows B hfit hsort) (layout_width rows B hfit hsort) k r.2.1).property j
  obtain ⟨m, hm⟩ := typedRow_surj_on_support rows B hfit hsort a.2 hq
  refine ⟨(a.1, (indexEquiv rows hsort k).symm m), Prod.ext rfl ?_⟩
  change typedRow rows B hfit ((indexEquiv rows hsort k) ((indexEquiv rows hsort k).symm m)) = _
  rwa [Equiv.apply_symm_apply]

omit hne in
private theorem card_list_slots :
    (Fintype.card (Fin 3 × Fin (emit rows k).length) : ℝ) =
      3 * (24 * (Fintype.card (Fin rows.size) : ℝ)) ^ k := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, emit_length]
  norm_num [Nat.cast_mul, Nat.cast_pow]

private noncomputable def listMass : ℝ :=
  (Fintype.card (Fin 3 × Fin (emit rows k).length) : ℝ)⁻¹

include hne in
private theorem row_count_pos : 0 < (emit rows k).length := by
  have hn : 0 < rows.size := by
    simpa using (Fintype.card_pos : 0 < Fintype.card (Fin rows.size))
  rw [emit_length]
  exact pow_pos (Nat.mul_pos (by decide) hn) _

include hne in
private theorem listMass_normalized :
    ∑ _a : Fin 3 × Fin (emit rows k).length, listMass rows k = 1 := by
  have hn : (Fintype.card (Fin 3 × Fin (emit rows k).length) : ℝ) ≠ 0 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (by decide) (row_count_pos rows k))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, listMass, mul_inv_cancel₀ hn]

theorem mass_at_entry (a : Fin 3 × Fin (emit rows k).length) :
    ComparisonFiberGame.mass (D rows B hfit hsort k) (sampleMap rows B hfit hsort k a) =
      listMass rows k := by
  let m := indexEquiv rows hsort k a.2
  let u : IndexedSample (Fin rows.size) k :=
    (a.1, (xOf rows m, sOf rows m), maskEquiv (2 * k) m.2.1, maskEquiv k m.2.2)
  have he : sampleMap rows B hfit hsort k a =
      sendSample (layout rows B hfit hsort) (layout_width rows B hfit hsort) u := by
    change (a.1, ((xOf rows m, yOf rows B hfit m), _)) =
      (a.1, ((xOf rows m, _), _))
    rw [yOf_slots rows B hfit hsort]; rfl
  rw [he, uniform_sample_mass]
  simp only [listMass, card_list_slots]

/-- Uniform row-occurrence and slot experiment for the literal list.
The typed Bob alphabet is injectively named by `variableCode`. -/
noncomputable def emittedGame :
    Game (Fin (emit rows k).length) (TypedKey rows.size B k) Answer Bool :=
  SampledComparisonGame.game (fun (_ : Fin 3 × Fin (emit rows k).length) => listMass rows k)
    (fun _ => by unfold listMass; positivity) (listMass_normalized rows k)
    Prod.snd (fun a => name (typedL rows B hfit hsort k) (publicRow rows B hfit hsort k a.2) a.1)
    (fun i => ((emit rows k)[i.val]'i.isLt).rhs)
    (fun _ y => ComparisonFiberGame.slot y)

def literalNameAt (r : FinalRow) (s : Fin 3) : Name :=
  if s = 0 then r.a else if s = 1 then r.b else r.c

/-- The chosen typed Bob question encodes the literal variable written
in the selected slot; the slot is not part of Bob's visible name. -/
theorem list_visible_name (i : Fin (emit rows k).length) (s : Fin 3) :
    variableCode (name (typedL rows B hfit hsort k) (publicRow rows B hfit hsort k i) s) =
      literalNameAt ((emit rows k)[i.val]'i.isLt) s := by
  rw [← row_eq_list_entry rows hsort k i]
  let a := indexEquiv rows hsort k i
  change variableCode (name (typedL rows B hfit hsort k) (typedRow rows B hfit a) s) =
    literalNameAt (comparisonRow rows (incidenceList a.1) a.2.1.val a.2.2.val) s
  fin_cases s
  · exact left_name rows B hfit hsort a
  · exact middle_name rows B hfit hsort a
  · exact right_name rows B hfit hsort a

set_option backward.isDefEq.respectTransparency false in
theorem emittedGame_questionWeight (i : Fin (emit rows k).length) (y : TypedKey rows.size B k) :
    (amplifiedGame (layout rows B hfit hsort) k).questionWeight
      (publicRow rows B hfit hsort k i) y =
      (emittedGame rows B hfit hsort k).questionWeight i y := by
  classical
  let d := D rows B hfit hsort k
  let e := sampleMap rows B hfit hsort k
  let rr := publicRow rows B hfit hsort k
  let L := typedL rows B hfit hsort k
  let w (a : PositionedRow (Fin k → Fin rows.size) (Fin k → Fin B) (ZMod 2) (2 * k) k) :=
    @ite ℝ (a.2 = rr i ∧ name L a.2 a.1 = y)
      (@instDecidableAnd _ _ (Classical.propDecidable (a.2 = rr i))
        (Classical.propDecidable (name L a.2 a.1 = y)))
      (ComparisonFiberGame.mass d a) 0
  have hz (a : PositionedRow (Fin k → Fin rows.size) (Fin k → Fin B) (ZMod 2) (2 * k) k)
      (ha : a ∉ Set.range e) : w a = 0 := by
    have hm : ComparisonFiberGame.mass d a = 0 := by
      by_contra hn
      exact ha (sampleMap_complete rows B hfit hsort k a
        (lt_of_le_of_ne (ComparisonRowSampling.weight_nonneg _ (fun x y => by exact_mod_cast d.nonnegative x y) a)
          (Ne.symm hn)))
    unfold w
    rw [hm]
    split <;> rfl
  change (∑ a, w a) = _
  rw [SupportedQuestionTransport.sum_supported e w hz]
  unfold emittedGame SampledComparisonGame.game SampledComparisonGame.pushedWeight
  refine Finset.sum_congr rfl fun a _ => ?_
  have ht : e a = (a.1, rr a.2) := rfl
  by_cases ha : a.2 = i ∧ name L (rr a.2) a.1 = y
  · have hb : (e a).2 = rr i ∧ name L (e a).2 (e a).1 = y := by
      rw [ht]
      exact ⟨congrArg rr ha.1, ha.2⟩
    unfold w
    rw [ite_eq_left hb, ite_eq_left ha]
    exact mass_at_entry rows B hfit hsort k a
  · have hb : ¬ ((e a).2 = rr i ∧ name L (e a).2 (e a).1 = y) := by
      rw [ht]
      exact fun h => ha ⟨rr.injective h.1, h.2⟩
    unfold w
    rw [ite_eq_right hb, ite_eq_right ha]

theorem emittedGame_predicate (i : Fin (emit rows k).length) (y : TypedKey rows.size B k)
    (a : Answer) (b : Bool) :
    (amplifiedGame (layout rows B hfit hsort) k).predicate (publicRow rows B hfit hsort k i) y a b =
      (emittedGame rows B hfit hsort k).predicate i y a b := by
  change (decide (parity3 a =
      ComparisonFiberGame.rhs (D rows B hfit hsort k) (1 : ZMod 2)
        (typedRow rows B hfit (indexEquiv rows hsort k i)) ∧
      responseAtSlot a (ComparisonFiberGame.slot y) = b)) =
    decide (parity3 a = ((emit rows k)[i.val]'i.isLt).rhs ∧
      responseAtSlot a (ComparisonFiberGame.slot y) = b)
  rw [typed_rhs]
  have h := congrArg FinalRow.rhs (row_eq_list_entry rows hsort k i)
  exact congrArg (fun s => decide (parity3 a = s ∧
    responseAtSlot a (ComparisonFiberGame.slot y) = b)) h

theorem fiber_questionWeight_off_range (x : TypedRow rows.size B k) (y : TypedKey rows.size B k)
    (hx : x ∉ Set.range (publicRow rows B hfit hsort k)) :
    (amplifiedGame (layout rows B hfit hsort) k).questionWeight x y = 0 := by
  classical
  let d := D rows B hfit hsort k
  simp only [amplifiedGame, HaltingLCSBinaryComparison.binaryGame, ComparisonFiberGame.fiber,
    SampledComparisonGame.game, SampledComparisonGame.pushedWeight]
  apply Finset.sum_eq_zero
  intro a _
  split
  · rename_i ha
    by_contra hn
    have hp : 0 < ComparisonFiberGame.mass d a :=
      lt_of_le_of_ne (ComparisonRowSampling.weight_nonneg _ (fun x y => by exact_mod_cast d.nonnegative x y) a)
        (Ne.symm hn)
    obtain ⟨z, hz⟩ := sampleMap_complete rows B hfit hsort k a hp
    exact hx ⟨z.2, (congrArg Prod.snd hz).trans ha.1⟩
  · rfl

theorem emittedGame_value_eq :
    entangledValue (emittedGame rows B hfit hsort k) =
      entangledValue (amplifiedGame (layout rows B hfit hsort) k) := by
  classical
  let : Nonempty (Fin (emit rows k).length) := ⟨⟨0, row_count_pos rows k⟩⟩
  let : Nonempty (TypedKey rows.size B k) := ⟨.inl (fun _ => Classical.choice inferInstance, fun _ => 0)⟩
  symm
  apply SupportedQuestionTransport.value_eq_of_zero_extension _ _
    (publicRow rows B hfit hsort k) (Function.Embedding.refl _)
  · exact emittedGame_questionWeight rows B hfit hsort k
  · exact emittedGame_predicate rows B hfit hsort k
  · rintro x y (h | h)
    · exact fiber_questionWeight_off_range rows B hfit hsort k x y h
    · exact (h ⟨y, rfl⟩).elim

/-- Literal-list 0.9135 soundness with one count across all arrays,
conditional only on the uniform unamplified base-gap premise. -/
theorem uniform_literal_comparison_9135_of_base_gap (g : ℝ) (hg : 0 < g) :
    ∃ k : ℕ, 0 < k ∧
      ∀ (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]
        (hfit : Fits rows B) (hsort : Sorted rows),
        g ≤ 1 - entangledValue (BaseGame.game (layout rows B hfit hsort)) →
          entangledValue (emittedGame rows B hfit hsort k) ≤ 9135 / 10000 := by
  obtain ⟨k, hk, hs⟩ := uniform_comparison_9135_of_base_gap g hg
  refine ⟨k, hk, ?_⟩
  intro rows B _ hfit hsort hgap
  rw [emittedGame_value_eq]
  exact hs (layout rows B hfit hsort) (layout_width rows B hfit hsort) hgap

theorem sortedListNonempty (rows : Array BaseRow) [Nonempty (Fin rows.size)] :
    Nonempty (Fin (SortedBaseRows.sortAll rows).size) :=
  ⟨Fin.cast (SortedBaseRows.sortAll_size rows).symm (Classical.choice inferInstance)⟩

/-- The genuine numeric output is the literal `orderedEmit` list,
which only sorts names within a base occurrence before emitting. -/
noncomputable def orderedGame (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]
    (hfit : Fits rows B)
    (hd : ∀ j : ℕ, j < rows.size → (rows.getD j default).Distinct) (k : ℕ) :
    Game (Fin (SortedBaseRows.orderedEmit rows k).length)
      (TypedKey (SortedBaseRows.sortAll rows).size B k) Answer Bool := by
  let : Nonempty (Fin (SortedBaseRows.sortAll rows).size) := sortedListNonempty rows
  exact emittedGame (SortedBaseRows.sortAll rows) B (sortAll_fits rows B hfit)
    (sortAll_sorted rows hd) k

/-- Same uniform count and threshold for the explicit sorted-name
emitter on arbitrary input row order. -/
theorem uniform_ordered_comparison_9135_of_base_gap (g : ℝ) (hg : 0 < g) :
    ∃ k : ℕ, 0 < k ∧
      ∀ (rows : Array BaseRow) (B : ℕ) [_hrows : Nonempty (Fin rows.size)]
        (hfit : Fits rows B) (hd : ∀ j : ℕ, j < rows.size → (rows.getD j default).Distinct),
        g ≤ 1 - entangledValue
          (@BaseGame.game (Fin (SortedBaseRows.sortAll rows).size) (Fin B) _ _ _
            (sortedListNonempty rows)
            (layout (SortedBaseRows.sortAll rows) B (sortAll_fits rows B hfit)
              (sortAll_sorted rows hd))) →
          entangledValue (orderedGame rows B hfit hd k) ≤ 9135 / 10000 := by
  obtain ⟨k, hk, hs⟩ := uniform_literal_comparison_9135_of_base_gap g hg
  refine ⟨k, hk, ?_⟩
  intro rows B _ hfit hd hgap
  let : Nonempty (Fin (SortedBaseRows.sortAll rows).size) := sortedListNonempty rows
  exact hs (SortedBaseRows.sortAll rows) B (sortAll_fits rows B hfit) (sortAll_sorted rows hd) hgap

/-- The public row lies on a positive affine incidence and its bit is
the literal bit in the emitted list. Useful also for perfect strategies. -/
theorem affine_support_at_entry (i : Fin (emit rows k).length) :
    0 < (D rows B hfit hsort k).weight (publicRow rows B hfit hsort k i).1.1
      (publicRow rows B hfit hsort k i).1.2 := by
  have hm := mass_at_entry rows B hfit hsort k (0, i)
  have hp : 0 < ComparisonFiberGame.mass (D rows B hfit hsort k)
      (sampleMap rows B hfit hsort k (0, i)) := by
    rw [hm]
    unfold listMass
    let : Nonempty (Fin (emit rows k).length) := ⟨⟨0, row_count_pos rows k⟩⟩
    positivity
  have hn := (D rows B hfit hsort k).nonnegative (publicRow rows B hfit hsort k i).1.1
    (publicRow rows B hfit hsort k i).1.2
  by_contra! h
  have hz := le_antisymm h hn
  unfold ComparisonFiberGame.mass ComparisonRowSampling.weight at hp
  change 0 < (((D rows B hfit hsort k).weight (publicRow rows B hfit hsort k i).1.1
    (publicRow rows B hfit hsort k i).1.2 : ℚ) : ℝ) * _ * _ / _ at hp
  rw [hz, Rat.cast_zero, zero_mul, zero_mul, zero_div] at hp
  exact (lt_irrefl 0 hp)

theorem affine_rhs_at_entry (i : Fin (emit rows k).length) :
    ComparisonFiberGame.rhs (D rows B hfit hsort k) (1 : ZMod 2)
      (publicRow rows B hfit hsort k i) = ((emit rows k)[i.val]'i.isLt).rhs := by
  change ComparisonFiberGame.rhs _ _ (typedRow rows B hfit (indexEquiv rows hsort k i)) = _
  rw [typed_rhs, row_eq_list_entry rows hsort k i]

end HaltingLCS.OrderedEmitValue

#print axioms HaltingLCS.OrderedEmitValue.emittedGame_value_eq
#print axioms HaltingLCS.OrderedEmitValue.list_visible_name
#print axioms HaltingLCS.OrderedEmitValue.uniform_literal_comparison_9135_of_base_gap
#print axioms HaltingLCS.OrderedEmitValue.uniform_ordered_comparison_9135_of_base_gap
