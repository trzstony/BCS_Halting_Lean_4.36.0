import NativeFreshRegisterPublicPath
import NativeFreshRegisterGlobalEnergy
import NativeSequentialInstrumentDilation

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeFreshRegister
open Matrix
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators

noncomputable section

variable {d T A P H B : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
  [Fintype P] [DecidableEq P] [DecidableEq H] [DecidableEq B]

theorem public_slots (pub : A → B) (l : List (LocalEvent P T H A)) :
    (l.map (publicOf pub)).map Prod.fst = l.map Prod.fst := by
  simp only [List.map_map]
  rfl

theorem records_inj_of_public (pub : A → B) (r : GlobalRecord P T A)
    (l m : List (LocalEvent P T H A)) (hf : (l.map Prod.fst).Nodup)
    (hp : l.map (publicOf pub) = m.map (publicOf pub))
    (hr : localRecords r l = localRecords r m) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons e l ih =>
    rcases e with ⟨⟨p,t⟩,h,a⟩
    cases m with
    | nil => simp at hp
    | cons e' m =>
      rcases e' with ⟨pt',h',a'⟩
      obtain ⟨he,hm⟩ := List.cons.inj hp
      have b1 : (p,t) = pt' := congrArg Prod.fst he
      have b2 : h = h' := congrArg (fun x : PublicEvent P T H B => x.2.1) he
      subst pt'; subst h'
      have ha : a = a' := by
        have hh := congrFun (congrFun hr p) t
        simpa only [localRecords,write,Function.update_self] using hh
      subst a'
      apply congrArg (List.cons ((p,t),h,a))
      apply ih m (List.nodup_cons.mp hf).2 hm
      have hs : l.map Prod.fst = m.map Prod.fst := by
        simpa only [public_slots] using congrArg (List.map Prod.fst) hm
      have hl := (List.nodup_cons.mp hf).1
      have hk : (p,t) ∉ m.map Prod.fst := hs ▸ hl
      funext q u
      by_cases hq : q = p
      · subst q
        by_cases hu : u = t
        · subst u
          exact (localRecords_fresh r hl).trans (localRecords_fresh r hk).symm
        · simpa only [localRecords,write,Function.update_self,Function.update_of_ne hu] using
            congrFun (congrFun hr p) u
      · simpa only [localRecords,write,Function.update_of_ne hq] using
          congrFun (congrFun hr q) u

theorem publicPath_probability (pub : A → B) (a₀ : A) (K : H → A → Matrix d d ℂ)
    (U : H → Matrix (d × A) (d × A) ℂ)
    (hU : ∀ h a, ancillaProj d a * (U h * ancillaEmbed d a₀) =
      ancillaEmbed d a * K h a)
    (l : List (PublicEvent P T H B)) (hf : (l.map Prod.fst).Nodup)
    (v : GlobalData P d → ℂ) :
    energy (publicPath pub U l *ᵥ (globalEmbed (fun _ : P => fun _ : T => a₀) *ᵥ v)) =
      ∑ m ∈ refinements pub l, energy (localOldPath K m *ᵥ v) := by
  classical
  let r₀ : GlobalRecord P T A := fun _ _ => a₀
  have hs (m : List (LocalEvent P T H A)) (hm : m ∈ refinements pub l) :
      (m.map Prod.fst).Nodup := by
    have hp := (mem_refinements pub l m).mp hm
    have he : m.map Prod.fst = l.map Prod.fst := by
      simpa only [public_slots] using congrArg (List.map Prod.fst) hp
    rw [he]
    exact hf
  have hi : Set.InjOn (localRecords (H := H) r₀) (↑(refinements pub l) : Set (List (LocalEvent P T H A))) := by
    intro m hm n hn he
    exact records_inj_of_public pub r₀ m n (hs m hm)
      (((mem_refinements pub l m).mp hm).trans ((mem_refinements pub l n).mp hn).symm) he
  rw [publicPath_eq_sum, Matrix.sum_mulVec]
  calc
    _ = energy (∑ m ∈ refinements pub l,
        globalEmbed (localRecords r₀ m) *ᵥ (localOldPath K m *ᵥ v)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      rw [Matrix.mulVec_mulVec, localPath_branch a₀ K U hU m (hs m hm),
        ← Matrix.mulVec_mulVec]
    _ = _ := global_coarsen_energy (localRecords r₀) (fun m => localOldPath K m *ᵥ v)
      (refinements pub l) hi

theorem publicPath_dilation (pub : A → B) (a₀ : A) (K : H → A → Matrix d d ℂ)
    (hK : ∀ h, ∑ a, (K h a)ᴴ * K h a = 1) :
    ∃ U : H → Matrix (d × A) (d × A) ℂ,
      (∀ t : T, ∀ h, lift t (U h) ∈ Matrix.unitaryGroup (d × (T → A)) ℂ) ∧
      ∀ (l : List (PublicEvent P T H B)) (_ : (l.map Prod.fst).Nodup)
        (v : GlobalData P d → ℂ),
        energy (publicPath pub U l *ᵥ (globalEmbed (fun _ : P => fun _ : T => a₀) *ᵥ v)) =
          ∑ m ∈ refinements pub l, energy (localOldPath K m *ᵥ v) := by
  choose U hU hBranch using fun h =>
    NativeSequentialInstrumentDilation.instrument_unitary (K h) (hK h) a₀
  exact ⟨U, fun t h => lift_unitary t (hU h), publicPath_probability pub a₀ K U hBranch⟩

end
end HaltingLCS.NativeFreshRegister

#print axioms HaltingLCS.NativeFreshRegister.publicPath_probability
#print axioms HaltingLCS.NativeFreshRegister.publicPath_dilation
