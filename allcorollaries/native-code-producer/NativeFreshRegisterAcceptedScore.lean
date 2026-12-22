import NativeFreshRegisterTranscript
import NativeAdaptivePhysicalRE

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeFreshRegister

open Matrix NativeSequentialUnitaryDensity NativeAdaptiveTranscript
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators
noncomputable section

variable {d E : Type*} [Fintype d] [DecidableEq d] [Fintype E] [DecidableEq E]

theorem taggedPartial_ranks (V : Verifier) (w : Input) (p : Prefix) (k : ℕ)
    (h : ∀ i < k, GoodEvent V w (V.event p i))
    (e : TaggedPublic V w (Clock V w)) (he : e ∈ taggedPartial V w p k h) :
    e.1.2 = rankSlot V w (localRank e.2.1) := by
  induction k with
  | zero => simp [taggedPartial] at he
  | succ k ih =>
    rw [taggedPartial,List.mem_cons] at he
    rcases he with rfl|he
    · rfl
    · exact ih _ he

theorem accepted_tag_exists (V : Verifier) (w : Input) (hw : V.WellFormed)
    (l : List NativeAdaptiveTranscript.Event) (hl : l ∈ V.acceptedPaths w) :
    ∃ q : List (TaggedPublic V w (Clock V w)),
      forgetSlots q = l ∧ (q.map Prod.fst).Nodup ∧
      (∀ U, CoherentFrames V w (rankSlot V w 0) (fun t => rankSlot V w (localRank t))
        (fun t => rankFrame (d := d) (E := E) V w (rankSlot V w 0) (localRank t)) U q) ∧
      (∀ e ∈ q, e.1.2 = rankSlot V w (localRank e.2.1)) := by
  obtain ⟨s,hs,a,ha,hbits,hacc,rfl⟩ := V.acceptedPaths_origin w hl
  have hg (i : ℕ) (hi : i < a.length) : GoodEvent V w (V.event (w,s,a) i) := by
    have hm : V.event (w,s,a) i ∈ V.path (w,s,a) := by
      unfold Verifier.path
      exact List.mem_reverse.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    exact ⟨V.accepted_event_party hw w hl hm,V.accepted_event_answer w hl hm⟩
  exact ⟨taggedPartial V w (w,s,a) a.length hg,
    (taggedPartial_forgets V w (w,s,a) _ hg).trans (V.path_eq_partial (w,s,a)).symm,
    taggedPartial_fresh V w (w,s,a) _ le_rfl ha.le hg,
    (fun U => taggedPartial_coherent V w (w,s,a) _ U _ le_rfl hg),
    taggedPartial_ranks V w (w,s,a) _ hg⟩

/-- Retain each accepted transcript occurrence, including duplicates from
different private seeds. Its fresh slots are reconstructed from local tags. -/
def taggedAccepted (V : Verifier) (w : Input) (hw : V.WellFormed) :
    {l // l ∈ V.acceptedPaths w} → List (TaggedPublic V w (Clock V w)) :=
  fun l => (accepted_tag_exists (d := d) (E := E) V w hw l.1 l.2).choose

theorem taggedAccepted_spec (V : Verifier) (w : Input) (hw : V.WellFormed)
    (l : {l // l ∈ V.acceptedPaths w}) :
    forgetSlots (taggedAccepted (d := d) (E := E) V w hw l) = l.1 ∧
    ((taggedAccepted (d := d) (E := E) V w hw l).map Prod.fst).Nodup ∧
    ∀ U, CoherentFrames V w (rankSlot V w 0) (fun t => rankSlot V w (localRank t))
      (fun t => rankFrame (d := d) (E := E) V w (rankSlot V w 0) (localRank t)) U
      (taggedAccepted (d := d) (E := E) V w hw l) :=
  let h := (accepted_tag_exists (d := d) (E := E) V w hw l.1 l.2).choose_spec
  ⟨h.1,h.2.1,h.2.2.1⟩

theorem taggedAccepted_ranks (V : Verifier) (w : Input) (hw : V.WellFormed)
    (l : {l // l ∈ V.acceptedPaths w}) (e : TaggedPublic V w (Clock V w))
    (he : e ∈ taggedAccepted (d := d) (E := E) V w hw l) :
    e.1.2 = rankSlot V w (localRank e.2.1) :=
  (accepted_tag_exists (d := d) (E := E) V w hw l.1 l.2).choose_spec.2.2.2 e he

theorem forgetSlots_inj_ranked {V : Verifier} {w : Input} (l m : List (TaggedPublic V w (Clock V w)))
    (hl : ∀ e ∈ l, e.1.2 = rankSlot V w (localRank e.2.1))
    (hm : ∀ e ∈ m, e.1.2 = rankSlot V w (localRank e.2.1))
    (hforget : forgetSlots l = forgetSlots m) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [forgetSlots]
  | cons e l ih =>
    cases m with
    | nil => simp [forgetSlots] at hforget
    | cons f m =>
      rcases e with ⟨⟨p,t⟩,h,b⟩
      rcases f with ⟨⟨q,u⟩,g,c⟩
      obtain ⟨heq,hrest⟩ := List.cons.inj hforget
      have hh : h = g := congrArg Prod.fst heq
      have hp : p = q := Fin.ext (congrArg (fun z : NativeAdaptiveTranscript.Event => z.2.1) heq)
      have hb : b = c := Fin.ext (congrArg (fun z : NativeAdaptiveTranscript.Event => z.2.2) heq)
      have ht : t = u := by
        have h1 : t = rankSlot V w (localRank h) := hl _ (List.mem_cons_self ..)
        have h2 : u = rankSlot V w (localRank g) := hm _ (List.mem_cons_self ..)
        exact h1.trans ((congrArg (fun x => rankSlot V w (localRank x)) hh).trans h2.symm)
      subst g; subst q; subst c; subst u
      exact congrArg (List.cons _) (ih m (fun e he => hl e (List.mem_cons_of_mem _ he))
        (fun e he => hm e (List.mem_cons_of_mem _ he)) hrest)

theorem taggedAccepted_type_irrel {d' E' : Type*} [Fintype d'] [DecidableEq d']
    [Fintype E'] [DecidableEq E'] (V : Verifier) (w : Input) (hw : V.WellFormed)
    (l : {l // l ∈ V.acceptedPaths w}) :
    taggedAccepted (d := d) (E := E) V w hw l = taggedAccepted (d := d') (E := E') V w hw l :=
  forgetSlots_inj_ranked _ _ (taggedAccepted_ranks V w hw l) (taggedAccepted_ranks V w hw l)
    ((taggedAccepted_spec V w hw l).1.trans (taggedAccepted_spec V w hw l).1.symm)


def instrumentScore (V : Verifier) (w : Input) (hw : V.WellFormed)
    (K : ℕ → Fin (V.answerCount w) × E → Matrix d d ℂ)
    (v : GlobalData (Fin (V.provers w)) d → ℂ) : ℝ :=
  (((V.acceptedPaths w).attach.map fun l => (↑((V.seedCount w : ℚ)⁻¹) : ℝ) *
    ∑ m ∈ refinements Prod.fst (taggedAccepted (d := d) (E := E) V w hw l), energy (localOldPath K m *ᵥ v)).sum) /
      energy v

theorem simulate_accepted_score (V : Verifier) (w : Input) (hw : V.WellFormed)
    (a₀ : Fin (V.answerCount w) × E)
    (K : ℕ → Fin (V.answerCount w) × E → Matrix d d ℂ)
    (hK : ∀ h, ∑ a, (K h a)ᴴ * K h a = 1)
    (v : GlobalData (Fin (V.provers w)) d → ℂ) :
    ∃ g : Gates (readoutDim (d := d) (E := E) V w (rankSlot V w 0)),
      (∀ h, g h ∈ Matrix.unitaryGroup (Fin (readoutDim (d := d) (E := E) V w (rankSlot V w 0))) ℂ) ∧
      ∃ z : Basis V w (readoutDim (d := d) (E := E) V w (rankSlot V w 0)) → ℂ,
        energy z = energy v ∧ physicalScore V w _ g z = instrumentScore V w hw K v := by
  obtain ⟨g,hg,z,hz,hpath⟩ := simulate_packed_paths V w (rankSlot V w 0)
    (fun t => rankSlot V w (localRank t))
    (fun t => rankFrame V w (rankSlot V w 0) (localRank t)) a₀ K hK v
  refine ⟨g,hg,z,hz,?_⟩
  unfold instrumentScore physicalScore pathScore
  dsimp only
  have hze : NativeSequentialUnitaryDensity.energy z = energy v := hz
  rw [hze]
  congr 1
  rw [List.map_map, ← List.attach_map_val (l := V.acceptedPaths w)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  obtain ⟨hl,hf,hc⟩ := taggedAccepted_spec (d := d) (E := E) V w hw l
  have hp := hpath _ hf hc
  rw [hl] at hp
  change (↑((V.seedCount w : ℚ)⁻¹) : ℝ) * energy (physicalPath V w _ g l.1 *ᵥ z) =
    (↑((V.seedCount w : ℚ)⁻¹) : ℝ) *
      ∑ m ∈ refinements Prod.fst (taggedAccepted (d := d) (E := E) V w hw l),
        energy (localOldPath K m *ᵥ v)
  rw [hp]

end
end HaltingLCS.NativeFreshRegister
#print axioms HaltingLCS.NativeFreshRegister.accepted_tag_exists

#print axioms HaltingLCS.NativeFreshRegister.simulate_accepted_score
