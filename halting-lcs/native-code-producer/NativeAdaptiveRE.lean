import NativeAdaptiveDataGeometry
import NativeSequentialRawCertificate

/-! r.e. threshold test for an effective finite adaptive transcript verifier,
in the explicit local-unitary and computational-basis-message semantics. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace HaltingLCS.NativeAdaptiveTranscript

open NativeSequentialRawPath
open Primrec

theorem program_valid (V : Verifier) (w : Input) {d : ℕ} (hd : 0 < d) :
    valid (V.programData (w,d)) := by
  refine ⟨by change 0 < countTags (V.rawPaths (w,d)); simp [countTags],
    by change 0 < V.seedCount w; unfold Verifier.seedCount; positivity,?_⟩
  intro p hp
  refine ⟨(V.rawPaths_length (w,d) p hp).le,fun s hs => ⟨tag_lt_count hp hs,?_⟩⟩
  change p ∈ V.rawPaths (w,d) at hp
  intro i j a b he
  obtain ⟨hlen,hrows⟩ := V.rawPath_step_shape (w,d) hp hs
  have hi : i.val < s.2.length := by rw [hlen]; exact i.isLt
  let r := s.2[i.val]'hi
  have hr : r ∈ s.2 := List.getElem_mem ..
  have hj : j.val < r.length := by rw [hrows r hr]; exact j.isLt
  have hij : some (a,b) ∈ r := by
    rw [List.getD_eq_getElem _ _ hi] at he
    change r.getD j.val none = _ at he
    rw [List.getD_eq_getElem _ _ hj] at he
    exact he ▸ List.getElem_mem ..
  exact V.rawPath_step_entries (w,d) hd hp hs hr hij

private theorem re_exists_of_computable_test {A B : Type} [Primcodable A] [Primcodable B]
    {f : A → B → Bool} (hf : Computable₂ f) :
    REPred fun a => ∃ b, f a b = true := by
  let query (p : A × ℕ) := ((Encodable.decode (α := B) p.2).map (f p.1)).getD false
  have hmap : Computable₂ (fun (p : A × ℕ) b => f p.1 b) :=
    (hf.comp (Computable.fst.comp (Computable.fst :
      Computable (Prod.fst : (A × ℕ) × B → A × ℕ))) Computable.snd).to₂
  have hc : Computable query :=
    Computable.option_getD (Computable.option_map (Primrec.decode.to_comp.comp Computable.snd) hmap)
      (Computable.const false)
  have hp : Partrec fun a => Nat.rfind fun n => Part.some (query (a,n)) :=
    Partrec.rfind hc.partrec.to₂
  apply hp.dom_re.of_eq
  intro a
  refine (Nat.rfind_dom' (p := fun n => (Part.some (query (a,n)) : Part Bool))).trans ?_
  constructor
  · rintro ⟨i,hi,_⟩
    rw [Part.mem_some_iff] at hi
    revert hi
    unfold query
    cases hd : Encodable.decode (α := B) i with
    | none => simp
    | some b =>
      intro hh
      exact ⟨b,hh.symm⟩
  · rintro ⟨b,hb⟩
    refine ⟨Encodable.encode b,?_,fun _ => by simp⟩
    simp [query,Encodable.encodek,hb]

def verifierWinAbove (V : Verifier) (p q : ℕ) (w : Input) : Prop :=
  ∃ (d : ℕ) (hd : 0 < d), HasWinAbove (V.programData (w,d)) (program_valid V w hd) ((p : ℝ)/q)

theorem verifierWinAbove_re (V : Verifier) (p q : ℕ) (hq : 0 < q) :
    REPred (verifierWinAbove V p q) := by
  let T := Input × (ℕ × Candidate)
  have hc : PrimrecPred fun z : NativeSequentialRawPath.Ctx =>
      NativeSequentialRawPath.check z.1.1 z.1.2.1 z.1.2.2 z.2 := check_rec
  obtain ⟨inst,hc⟩ := hc
  let f : T → Bool := fun z =>
    decide (0 < z.2.1) &&
      @decide (NativeSequentialRawPath.check (V.programData (z.1,z.2.1)) p q z.2.2)
        (inst ((V.programData (z.1,z.2.1),p,q),z.2.2))
  have hd := V.programData_comp.comp
    ((Computable.fst : Computable (Prod.fst : T → Input)).pair (Computable.fst.comp Computable.snd))
  have htab := ((hd.pair (Computable.const (p,q))).pair (Computable.snd.comp Computable.snd))
  have hf : Computable f :=
    Primrec.and.to_comp.comp
      (((Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)).decide :
        Primrec (fun z : T => decide (0 < z.2.1))).to_comp)
      (hc.to_comp.comp htab)
  apply (re_exists_of_computable_test hf.to₂).of_eq
  intro w
  constructor
  · rintro ⟨⟨d,c⟩,hc⟩
    simp only [f,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact ⟨d,hc.1,(NativeSequentialRawPath.exists_check_iff _ (program_valid V w hc.1) p q hq).1 ⟨c,hc.2⟩⟩
  · rintro ⟨d,hd,h⟩
    obtain ⟨c,hc⟩ := (NativeSequentialRawPath.exists_check_iff _ (program_valid V w hd) p q hq).2 h
    exact ⟨(d,c),by simp only [f,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨hd,hc⟩⟩

/-- A standard strict acceptance separator for every effective verifier
having an adaptive finite unitary-path soundness/completeness gap. -/
theorem adaptive_unitary_gap_subset_RE {P : Input → Prop} (V : Verifier)
    (p q : ℕ) (hq : 0 < q)
    (h : ∀ w, P w ↔ verifierWinAbove V p q w) : REPred P :=
  (verifierWinAbove_re V p q hq).of_eq fun w => (h w).symm

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.adaptive_unitary_gap_subset_RE
