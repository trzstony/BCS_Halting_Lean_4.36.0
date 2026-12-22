import NativeGeneralComparisonRuntimeCoverage
import NativeKernelEmittedShortWidths

/-! The CVY and short-question catalogues are disjoint (player tag or
Alice parity). Budget bounds apply to the catalogue's actual question
records, without needing to inspect or change their honest answers. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace HaltingLCS.NativeActualCatalogueDomain

open NativeCompleteHonestCatalogue (Ready questions tables emit)
open NativeHonestDualCatalogue (Question questionKey catalogue_nodup)
open NativeCVYHonestCatalogue (Build fromDraws fromDraws_mem visibleTag prepareBuild
  visibleTag_question fromDraws_visibleTags_nodup keyTag)
open NativeCVYHonestState (actualGeom)
open NativeCVYInventory (maskBudget)
open NativeLegalViewPackets (CoefficientView)
open Papers.LowTotalDegree.Tuple (nativeLayoutFieldBudget)

private theorem cvy_key (b : Build) (q : Question) (hq : q ∈ fromDraws b) :
    (questionKey q).1 = true ∨ ∃ j : ℕ, (questionKey q).2 = 2*j := by
  obtain ⟨_,_,k,_,rfl⟩ := (fromDraws_mem b q).mp hq
  change (visibleTag _).1 = true ∨ ∃ j : ℕ, (visibleTag _).2 = 2*j
  rw [visibleTag_question]
  cases k with
  | inl k => exact Or.inr ⟨NativeCVYPackets.aliceID k,rfl⟩
  | inr k => exact Or.inl rfl

private theorem short_key (vs : List CoefficientView) (rows : List NativeCoefficientRows.Row)
    (q : Question) (hq : q ∈ NativeShortHonestCatalogue.questions (vs,rows)) :
    (questionKey q).1 = false ∧ ∃ j : ℕ, (questionKey q).2 = 2*j+1 := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
  exact ⟨rfl,v.2.1,rfl⟩

theorem emittedCatalogue_nodup (x : Ready)
    (hShort : ((NativeShortHonestCatalogue.questions (x.2.2,tables x.1)).map questionKey).Nodup) :
    (emit x).1.Nodup := by
  apply catalogue_nodup
  unfold questions
  rw [List.map_append]
  apply List.pairwise_append.mpr
  refine ⟨fromDraws_visibleTags_nodup (x.1,x.2.1),hShort,?_⟩
  intro a ha b hb he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hFalse,j,hOdd⟩ := short_key _ _ v hv
  rcases cvy_key _ u hu with hTrue | ⟨i,hEven⟩
  · have ht := congrArg Prod.fst he
    rw [hTrue,hFalse] at ht
    contradiction
  · have hp := congrArg Prod.snd he
    rw [hEven,hOdd] at hp
    omega

private theorem cvy_budget (p : Build) (q : Question) (hq : q ∈ fromDraws p) :
    2 ^ q.2.1 ≤ nativeLayoutFieldBudget q.1 := by
  obtain ⟨_,_,k,_,rfl⟩ := (fromDraws_mem p q).mp hq
  cases k with
  | inl a => exact NativeCVYHonestCatalogue.aliceQuestion_maskBudget p.2.1 _ a
  | inr b => exact NativeCVYHonestCatalogue.bobQuestion_maskBudget p.2.1 _ b

theorem catalogue_budgets (x : Ready)
    (hShort : ∀ v ∈ x.2.2, NativeCodeMaskDraws.admitted
      (v.1,1,(NativeLegalLinearImage.imageBasis v.2.2.2.1).length,1)) :
    ∀ q ∈ questions x, 2 ^ q.2.1 ≤ nativeLayoutFieldBudget q.1 := by
  intro q hq
  rcases List.mem_append.mp hq with hh | hh
  · exact cvy_budget _ q hh
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
    let r := (NativeLegalLinearImage.imageBasis v.2.2.2.1).length
    have hv' := (NativeCodeMaskDraws.admitted_iff _).mp (hShort v hv)
    have hpow : 2^r ≤ v.1 :=
      (Nat.pow_le_pow_right (by decide) (show r ≤ 1+r+1 by omega)).trans hv'
    have hb : v.1 ≤ nativeLayoutFieldBudget v.1 := by unfold nativeLayoutFieldBudget; omega
    exact hpow.trans hb

end HaltingLCS.NativeActualCatalogueDomain

#print axioms HaltingLCS.NativeActualCatalogueDomain.emittedCatalogue_nodup
#print axioms HaltingLCS.NativeActualCatalogueDomain.catalogue_budgets
