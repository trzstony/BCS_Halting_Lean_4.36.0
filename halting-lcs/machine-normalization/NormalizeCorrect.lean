import HardwiredInput
import NormalizedMachineBridge

/-! Unbounded semantic correctness of the executable normalizer:
arbitrary two-sided TM0/input halting iff termination on the marked blank
tape at the left end, with no crossing of that end. -/

namespace HaltingLCS.NormalizeCorrect

open Turing HaltingLCS.MarkedReturn HaltingLCS.FoldMachine HaltingLCS.HardwiredInput
open HaltingLCS.NormalizedMachineBridge
open Papers.LowTotalDegree.BCSHalting.TableauTM0

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

theorem initial_representation {input : List Γ} {T : Tape (Symbol Γ)}
    (h : Filled input input.length T 0) :
    Represents (TM0.init (Λ := Λ) input) false 0 T := by
  refine ⟨le_rfl, h.marked, fun i => ?_⟩
  change (TM0.init (Λ := Λ) input).Tape.nth (i - 0) = track (side i) (MarkedReturn.read T 0 (physPos i))
  rw [sub_zero]
  cases i with
  | ofNat n =>
    have hn : ¬ (n : ℤ) < 0 := by omega
    change (TM0.init (Λ := Λ) input).Tape.nth (n : ℤ) =
      track (side (n : ℤ)) (MarkedReturn.read T 0 (physPos (n : ℤ)))
    simp only [side, physPos, decide_eq_false hn, ite_eq_right hn]
    have hh := h.positive n
    by_cases hi : n < input.length
    · rw [ite_eq_left hi] at hh
      exact (init_symbol_nonnegative (Λ := Λ) input n).trans hh.symm
    · rw [ite_eq_right hi] at hh
      exact ((init_symbol_nonnegative (Λ := Λ) input n).trans
        (List.getD_eq_default _ _ (by omega))).trans hh.symm
  | negSucc n =>
    have hn : Int.negSucc n < 0 := by omega
    have hp : physPos (Int.negSucc n) = (n : ℤ) := by
      rw [physPos, ite_eq_left hn]
      omega
    rw [hp, side, decide_eq_true hn, h.negative n]
    exact init_symbol_negative (Λ := Λ) input n

theorem folded_reaches (M : TM0.Machine Γ Λ) (input : List Γ)
    {c d : TM0.Cfg Γ Λ} (h : TM0.Reaches M c d) {neg : Bool} {p : ℤ}
    {T : Tape (Symbol Γ)} (hR : Represents c neg p T) :
    ∃ neg' p' T', Represents d neg' p' T' ∧
      SafeReach (normalize M input) (⟨simulate neg c.q, T⟩, p)
        (⟨simulate neg' d.q, T'⟩, p') := by
  induction h with
  | refl => exact ⟨neg, p, T, hR, Relation.ReflTransGen.refl⟩
  | @tail b d _ hbd ih =>
    obtain ⟨neg', p', T', hB, hreach⟩ := ih
    obtain ⟨neg'', p'', T'', hD, hstep⟩ :=
      forward_step M (normalize M input) simulate returning (simulation_rule M input)
        hB (Option.mem_def.mp hbd)
    exact ⟨neg'', p'', T'', hD, hreach.tail hstep⟩

theorem accepts_normalized_of_halts (M : TM0.Machine Γ Λ) (input : List Γ)
    (h : (TM0.eval M input).Dom) : LeftReturningRun (normalize M input) leftMark := by
  let N := normalize M input
  obtain ⟨T, hT, hprep⟩ := prepared_input M input
  obtain ⟨n, hn⟩ := (terminal_iterate_iff_dom M input).2 h
  let c := history M input n
  have hc : TM0.step M c = none := hn
  have hreach : TM0.Reaches M (TM0.init input) c := reaches_latched_iterate M _ _
  obtain ⟨neg, p, U, hU, hf⟩ :=
    folded_reaches M input hreach (initial_representation (Λ := Λ) hT)
  have hr := source_terminal_step M N simulate returning (simulation_rule M input) hU hc
  let pN := p.toNat
  have hpN : (pN : ℤ) = p := Int.toNat_of_nonneg hU.safe
  have hm : MarkerAt U pN := hpN.symm ▸ hU.marked
  obtain ⟨V, hret, _⟩ := sweep_to_marker N returning accept (return_rule M input) pN U hm
  rw [hpN] at hret
  have hall := ((hprep.trans hf).tail hr).trans hret
  obtain ⟨t, ht, hsafe⟩ := safeReach_iterate (show (0 : ℤ) ≤ 0 from le_rfl) hall
  have hpair : (history N [leftMark] t, headHistory N [leftMark] 0 t) =
      (⟨accept, V⟩, 0) := (init_iterate N [leftMark] t).symm.trans ht
  refine ⟨t, ?_, congrArg Prod.snd hpair, ?_⟩
  · rw [show history N [leftMark] t = ⟨accept, V⟩ from congrArg Prod.fst hpair]
    exact terminal_iff.mpr (accept_rule M input V.head)
  · intro k hk
    have hh := hsafe k hk
    rw [init_iterate] at hh
    exact hh

theorem simulation_live (M : TM0.Machine Γ Λ) (input : List Γ) (neg : Bool)
    (q : Λ) (T : Tape (Symbol Γ)) :
    TM0.step (normalize M input) ⟨simulate neg q, T⟩ ≠ none := by
  rw [ne_eq, terminal_iff, simulation_rule]
  unfold action
  split <;> simp

theorem nonhalting_stays_in_simulation (M : TM0.Machine Γ Λ) (input : List Γ)
    (hno : ¬ (TM0.eval M input).Dom) {T : Tape (Symbol Γ)} (hT : Filled input input.length T 0)
    (t : ℕ) :
    ∃ neg p U, Represents (history M input t) neg p U ∧
      (advance (normalize M input))^[t] (⟨simulate false (default : Λ), T⟩, 0) =
        (⟨simulate neg (history M input t).q, U⟩, p) := by
  induction t with
  | zero => exact ⟨false, 0, T, initial_representation hT, rfl⟩
  | succ t ih =>
    obtain ⟨neg, p, U, hU, hrun⟩ := ih
    cases h : TM0.step M (history M input t) with
    | none => exact (hno ((terminal_iterate_iff_dom M input).1 ⟨t, h⟩)).elim
    | some c =>
      obtain ⟨neg', p', V, hV, hs⟩ :=
        forward_step M (normalize M input) simulate returning (simulation_rule M input) hU h
      have hc : history M input (t + 1) = c := by
        rw [history_succ, latchedStep, h]
        rfl
      rw [hc]
      exact ⟨neg', p', V, hV, by rw [Function.iterate_succ_apply', hrun, advance_some hs.1]⟩

/-- Ordinary halting of the normalization already implies source halting:
in the nonhalting case every configuration after the checked prefix is live. -/
theorem halts_of_normalized_halts (M : TM0.Machine Γ Λ) (input : List Γ)
    (h : (TM0.eval (normalize M input) [leftMark]).Dom) : (TM0.eval M input).Dom := by
  by_contra hno
  let N := normalize M input
  obtain ⟨T, hT, hprep⟩ := prepared_input M input
  obtain ⟨p, hp, _⟩ := safeReach_iterate (show (0 : ℤ) ≤ 0 from le_rfl) hprep
  obtain ⟨t, ht⟩ := (terminal_iterate_iff_dom N [leftMark]).2 h
  let s := max t p
  have hs : t ≤ s := le_max_left t p
  have hps : p ≤ s := le_max_right t p
  have hz : TM0.step N (history N [leftMark] s) = none := by
    obtain ⟨k, he⟩ := Nat.exists_eq_add_of_le hs
    rw [he]
    change TM0.step N ((latchedStep N)^[t + k] (TM0.init [leftMark])) = none
    rw [terminal_iterate_pad N _ t ht k]
    exact ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hps
  obtain ⟨neg, x, U, _, hrun⟩ := nonhalting_stays_in_simulation M input hno hT k
  have hsim : (advance N)^[s] (TM0.init [leftMark], 0) =
      (⟨simulate neg (history M input k).q, U⟩, x) := by
    rw [hk, Nat.add_comm p k, Function.iterate_add_apply, hp]
    exact hrun
  have hn : history N [leftMark] s = ⟨simulate neg (history M input k).q, U⟩ :=
    congrArg Prod.fst ((init_iterate N [leftMark] s).symm.trans hsim)
  rw [hn] at hz
  exact simulation_live M input neg _ U hz

theorem halts_iff_normalized_accepts_at_left (M : TM0.Machine Γ Λ) (input : List Γ) :
    (TM0.eval M input).Dom ↔ LeftReturningRun (normalize M input) leftMark := by
  refine ⟨accepts_normalized_of_halts M input, ?_⟩
  rintro ⟨t, ht, _, _⟩
  exact halts_of_normalized_halts M input
    ((terminal_iterate_iff_dom (normalize M input) [leftMark]).1 ⟨t, ht⟩)


/-- Every terminating iterate of the actual compiled machine has the required
leftmost return and guarded history, not only one selected terminating iterate. -/
theorem normalized_terminal_at_left (M : TM0.Machine Γ Λ) (input : List Γ) (t : ℕ)
    (ht : TM0.step (normalize M input) (history (normalize M input) [leftMark] t) = none) :
    headHistory (normalize M input) [leftMark] 0 t = 0 ∧
      ∀ n ≤ t, 0 ≤ headHistory (normalize M input) [leftMark] 0 n := by
  let N := normalize M input
  have hh : (TM0.eval N [leftMark]).Dom := (terminal_iterate_iff_dom N [leftMark]).1 ⟨t, ht⟩
  have hs := halts_of_normalized_halts M input hh
  obtain ⟨r, hr, hzero, hsafe⟩ := accepts_normalized_of_halts M input hs
  by_cases hl : t ≤ r
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
    have hpos := headHistory_pad N [leftMark] 0 t ht k
    rw [← hk, hzero] at hpos
    exact ⟨hpos.symm, fun n hn => hsafe n (hn.trans hl)⟩
  · have hpos : ∀ n, r ≤ n → headHistory N [leftMark] 0 n = 0 := by
      intro n hn
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
      rw [hk, headHistory_pad N [leftMark] 0 r hr, hzero]
    refine ⟨hpos t (by omega), fun n hn => ?_⟩
    by_cases hrn : n ≤ r
    · exact hsafe n hrn
    · rw [hpos n (by omega)]

end HaltingLCS.NormalizeCorrect

#print axioms HaltingLCS.NormalizeCorrect.initial_representation
#print axioms HaltingLCS.NormalizeCorrect.folded_reaches
#print axioms HaltingLCS.NormalizeCorrect.accepts_normalized_of_halts
#print axioms HaltingLCS.NormalizeCorrect.halts_of_normalized_halts
#print axioms HaltingLCS.NormalizeCorrect.halts_iff_normalized_accepts_at_left

#print axioms HaltingLCS.NormalizeCorrect.normalized_terminal_at_left
