import NativeRuntimePresentationDefect
import NativeJoinedRenaming

/-! Interpret a normalized list of positive rational weights as a PMF
on the occurrence ordinals, and push it to the words. The support is
exactly the set of emitted words, with repeated occurrences summed. -/
set_option autoImplicit false
set_option maxHeartbeats 170000
namespace HaltingLCS.NativeOccurrenceRationalLaw

open Papers.LowTotalDegree.BCSHalting
open CVY.Weighted
open HaltingLCSCodeNamedPresentation (realExpect realExpect_map_finite)
open NativeCodeWeightedJoin (Rows Word WeightedRow value)
open scoped BigOperators

noncomputable section
variable {A : Type} (l : Rows A)

structure FullMass : Prop where
  total : (l.map value).sum = 1
  positive : ∀ r ∈ l, 0 < value r

variable (H : FullMass l)

def weight (i : Fin l.length) : ℚ≥0 :=
  ⟨value (l.get i), (H.positive _ (List.get_mem _ i)).le⟩

theorem weight_total : ∑ i, weight l H i = 1 := by
  apply NNRat.coe_injective
  rw [NNRat.cast_sum,NNRat.cast_one]
  change (∑ i : Fin l.length, value (l.get i)) = 1
  rw [← List.sum_ofFn]
  exact (congrArg List.sum (List.ofFn_getElem_eq_map l value)).trans H.total

def ordinalLaw : PMF (Fin l.length) := rationalLaw (weight l H) (weight_total l H)

def wordLaw : PMF (Word A) := (ordinalLaw l H).map (fun i => (l.get i).1)

theorem wordLaw_rational : HasRationalMass (wordLaw l H) :=
  hasRationalMass_map _ (hasRationalMass_rationalLaw _ _)

theorem ordinalLaw_toReal (i : Fin l.length) :
    (ordinalLaw l H i).toReal = (value (l.get i) : ℝ) := by
  rw [ordinalLaw,rationalLaw,PMF.ofFintype_apply,ENNReal.toReal_ofReal]
  · rfl
  · exact_mod_cast (H.positive _ (List.get_mem _ i)).le

theorem ordinalLaw_full : (ordinalLaw l H).support = Set.univ := by
  ext i
  have hp : 0 < (ordinalLaw l H i).toReal := by
    rw [ordinalLaw_toReal]
    exact_mod_cast H.positive _ (List.get_mem _ i)
  exact iff_true_intro (fun hz => by simp [hz] at hp)

theorem wordLaw_support (w : Word A) : w ∈ (wordLaw l H).support ↔ w ∈ l.map Prod.fst := by
  rw [wordLaw, PMF.mem_support_map_iff, ordinalLaw_full]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ i)
  · intro hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    exact ⟨i,Set.mem_univ _,congrArg Prod.fst hi⟩

theorem wordLaw_expectation (f : Word A → ℝ) :
    realExpect (wordLaw l H) f = ∑ i : Fin l.length, (value (l.get i) : ℝ) * f (l.get i).1 := by
  rw [wordLaw,realExpect_map_finite]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun a : ℝ => a * f (l.get i).1) (ordinalLaw_toReal l H i))

end
end HaltingLCS.NativeOccurrenceRationalLaw

#print axioms HaltingLCS.NativeOccurrenceRationalLaw.wordLaw_rational
#print axioms HaltingLCS.NativeOccurrenceRationalLaw.wordLaw_support
#print axioms HaltingLCS.NativeOccurrenceRationalLaw.wordLaw_expectation
