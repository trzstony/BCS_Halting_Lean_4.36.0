import NativeGeneralComparisonReadyOccurrences
import NativeGeneralComparisonRuntimeCoverage
import NativeRootCompletionExpectation
import NativeFourierTableExpectation
import NativeCompleteCatalogueWidths

/-! The two physically emitted standalone code halves are the exact
completed law, tested against every rational raw-word observable. No
renaming or registry equality supplied by another compiler is assumed. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCodeLaw

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeCompleteHonestCatalogue (Ready emit data catalogue ready_label_widths)
open NativeCodeFourierTickets (Packet forTable forTable_pos)
open NativeCVYOccurrenceLaw (mass)
open NativeCodeWeightedJoin (expect value rootBlock scaleRow scaleRows)
open NativeCodeScopedTags (identifyWord)
open NativeCodeJoinedEmitter (identifyRows complete_expect_exact)
open NativeGeneralComparison (Cover emitted_fourier_length forTable_word_support readyOccurrenceWord
  readyOccurrenceWord_raw readyTicketLaw_mass ticketLaw)
open scoped BigOperators

noncomputable section
attribute [local irreducible] emit forTable readyOccurrenceWord ticketLaw

def rawWord (E : NativeCodeExtras.Input)
    (w : CVYFullWordWalk.Word (Generator (NativeCodeExtras.labels E))) :
    NativeCodeExtras.Word :=
  w.map (Prod.map (NativeCodeExtras.genOf E) id)

private theorem extra_mean (E : NativeCodeExtras.Input) (hE : NativeCodeExtras.Widths E)
    (f : NativeCodeExtras.Word → ℚ) :
    expect f (NativeCodeExtras.uniform E) =
      (∑ e : ExtraIndex (NativeCodeExtras.labels E), f (rawWord E (extraWord _ e))) /
        Fintype.card (ExtraIndex (NativeCodeExtras.labels E)) := by
  obtain ⟨equiv,h⟩ := NativeCodeExtras.uniform_exact E hE
  simp only [h,expect,List.map_ofFn,Function.comp_def,List.sum_ofFn,
    NativeCodeWeightedJoin.value,Nat.cast_one]
  rw [Finset.sum_div]
  apply Fintype.sum_equiv equiv
  intro i
  change 1 / _ * f (NativeCodeExtras.encodedExtraWord E (equiv i)) =
    f (rawWord E (extraWord _ (equiv i))) / _
  rw [show NativeCodeExtras.encodedExtraWord E (equiv i) =
    rawWord E (extraWord _ (equiv i)) from rfl]
  ring

variable (X : Ready) (ps : List Packet)
local notation "E" => (emit X).2
local notation "L" => NativeCodeExtras.labels E
local notation "catalog" => (emit X).1

theorem identified_ticket (d : Fin (emit X).1.length) (hCover : ∀ t ∈ ps, Cover X t) (i : Fin (forTable ps).length) :
    identifyWord (catalog,((forTable ps).get i).1) =
      rawWord E (liftWord L (readyOccurrenceWord X ps d i)) := by
  have h := readyOccurrenceWord_raw X ps d i
    (forTable_word_support catalog ps hCover _ (List.get_mem _ i))
  refine h.symm.trans ?_
  unfold rawWord liftWord NativeGeneralComparison.renameWord
  rw [List.map_map]
  rfl

theorem fourier_mean (d : Fin (emit X).1.length) (hCover : ∀ t ∈ ps, Cover X t)
    (hTotal : ((forTable ps).map (fun t => mass t.2)).sum = 1) (f : NativeCodeExtras.Word → ℚ) :
    (expect f (identifyRows (catalog,forTable ps)) : ℝ) =
      ∑ i, (ticketLaw (forTable ps) hTotal i).toReal * (f (rawWord E (liftWord L (readyOccurrenceWord X ps d i))) : ℝ) := by
  simp only [identifyRows,expect,List.map_map,Function.comp_def]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [readyTicketLaw_mass ps hTotal i, ← identified_ticket X ps d hCover i]
  simp only [NativeCodeWeightedJoin.value, mass, Rat.cast_div, Rat.cast_natCast, List.get_eq_getElem]

theorem completed_mean (d : Fin (emit X).1.length) (hCover : ∀ t ∈ ps, Cover X t)
    (hTotal : ((forTable ps).map (fun t => mass t.2)).sum = 1)
    [Nonempty (ExtraIndex L)] (f : NativeCodeExtras.Word → ℚ) :
    (expect f (NativeCodeWeightedJoin.rootBlock
      (2,identifyRows (catalog,forTable ps),NativeCodeExtras.uniform E)) : ℝ) =
    realExpect (completedLaw L ((ticketLaw (forTable ps) hTotal).map (readyOccurrenceWord X ps d))) (fun w => (f (rawWord E w) : ℝ)) := by
  rw [complete_expect_exact, ← fourier_mean X ps d hCover hTotal]
  simp only [NativeCodeWeightedJoin.rootBlock,NativeCodeWeightedJoin.expect_append,
    NativeCodeWeightedJoin.expect_scale,extra_mean E (ready_label_widths X)]
  push_cast
  ring

abbrev emittedRows : List NativeCodeExtras.WordTicket :=
  rootBlock (2, identifyRows (catalog,forTable ps), NativeCodeExtras.uniform E)

theorem rows_mass_pos (hCover : ∀ t ∈ ps, Cover X t) (hPositive : ∀ q ∈ ps, 0 < NativeRootMassArithmetic.value q.2.2.2)
    (a : NativeCodeExtras.WordTicket) (ha : a ∈ emittedRows X ps) : 0 < value a := by
  change a ∈ scaleRows (2,identifyRows (catalog,forTable ps)) ++
    scaleRows (2,NativeCodeExtras.uniform E) at ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    rw [NativeCodeWeightedJoin.scaleRow_exact]
    apply div_pos _ (by norm_num)
    exact forTable_pos ps (fun p hp => (hCover p hp).1) hPositive q hq
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,he⟩ := NativeCodeExtras.uniform_exact E (ready_label_widths X)
    rw [he] at ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    rw [NativeCodeWeightedJoin.scaleRow_exact]
    have hc : 0 < Fintype.card (ExtraIndex L) := Fintype.card_pos_iff.mpr ⟨e i⟩
    change 0 < (1 / (Fintype.card (ExtraIndex L) : ℚ)) / 2
    positivity

theorem rows_length (a : NativeCodeExtras.WordTicket) (ha : a ∈ emittedRows X ps) :
    a.1.length ≤ 4 := by
  change a ∈ scaleRows (2,identifyRows (catalog,forTable ps)) ++
    scaleRows (2,NativeCodeExtras.uniform E) at ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    simpa only [scaleRow, identifyWord, List.length_map] using emitted_fourier_length ps q hq
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,he⟩ := NativeCodeExtras.uniform_exact E (ready_label_widths X)
    rw [he] at ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    simpa only [scaleRow, NativeCodeExtras.encodedExtraWord, List.length_map] using
      extraWord_length L (e i)

end
end HaltingLCS.NativeStandaloneCodeLaw

#print axioms HaltingLCS.NativeStandaloneCodeLaw.identified_ticket
#print axioms HaltingLCS.NativeStandaloneCodeLaw.fourier_mean
#print axioms HaltingLCS.NativeStandaloneCodeLaw.completed_mean

#print axioms HaltingLCS.NativeStandaloneCodeLaw.rows_mass_pos
#print axioms HaltingLCS.NativeStandaloneCodeLaw.rows_length
