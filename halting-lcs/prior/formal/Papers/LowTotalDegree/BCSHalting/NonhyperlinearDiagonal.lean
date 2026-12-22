module

public import Papers.LowTotalDegree.BCSHalting.BaseCertificateComputability
public import Papers.LowTotalDegree.BCSHalting.UniversalTM0Pipeline
public import Mathlib.Computability.RE
import Mathlib.Tactic

/-! Exact finite-conjugate search for identity in a finitely presented group,
and the self-code diagonal on the same universal program type as the verifier. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearDiagonal

open Primrec BaseNormalClosureCertificate BaseCertificateComputability
open UniversalTM0Pipeline (Program)

def relators {V : Type} (L : List (Word V)) : Set (FreeGroup V) :=
  {r | ∃ w ∈ L, FreeGroup.mk w = r}

def Kills {V : Type} (L : List (Word V)) (w : Word V) : Prop :=
  PresentedGroup.mk (relators L) (FreeGroup.mk w) = 1

def padded {V : Type} (L : List (Word V)) (i : ℕ) : Word V := L.getD i []

private theorem relators_subset_padded {V : Type} (L : List (Word V)) :
    relators L ⊆ Set.range (fun i => FreeGroup.mk (padded L i)) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
  exact ⟨i.val, congrArg FreeGroup.mk (List.getD_eq_getElem _ _ i.isLt)⟩

private theorem mk_padded {V : Type} (L : List (Word V)) (i : ℕ) :
    PresentedGroup.mk (relators L) (FreeGroup.mk (padded L i)) = 1 := by
  by_cases hi : i < L.length
  · rw [padded, List.getD_eq_getElem L [] hi]
    exact PresentedGroup.one_of_mem ⟨_, List.getElem_mem hi, rfl⟩
  · rw [padded, List.getD_eq_getElem?_getD, getElem?_neg L i hi, Option.getD_none]
    exact map_one (PresentedGroup.mk (relators L))

variable {V : Type} [Primcodable V] [DecidableEq V]

def test (a : List (Word V) × Word V) (i : ℕ) : Bool :=
  certificateAt (fun j => FreeGroup.mk (padded a.1 j)) (FreeGroup.mk a.2) i

theorem test_rec : Primrec₂ (test (V := V)) :=
  (certAt_rec (fun (a : List (Word V) × Word V) j => padded a.1 j)
    (((list_getD ([] : Word V)).comp (fst.comp fst) snd).to₂) Prod.snd snd).to₂

theorem test_exists_iff (L : List (Word V)) (w : Word V) :
    (∃ i, test (L,w) i = true) ↔ Kills L w := by
  constructor
  · rintro ⟨i, hi⟩
    unfold test certificateAt at hi
    split at hi
    · rename_i cert he
      have hw := of_decide_eq_true hi
      let q := PresentedGroup.mk (relators L)
      change q (FreeGroup.mk w) = 1
      rw [← hw, ← eval_map]
      have hR : (fun k => q (FreeGroup.mk (padded L k))) = fun _ => 1 :=
        funext (mk_padded L)
      rw [hR]
      generalize List.map (Letter.map q) cert.interpret = S
      induction S with
      | nil => rfl
      | cons s S ih =>
        change s.eval (fun _ => 1) * eval (fun _ => 1) S = 1
        rw [ih, mul_one]
        simp [Letter.eval]
    · contradiction
  · intro h
    apply exists_certificateAt
    exact Subgroup.normalClosure_mono (relators_subset_padded L)
      (PresentedGroup.mk_eq_one_iff.mp h)

omit [DecidableEq V] in
theorem kills_re : REPred fun a : List (Word V) × Word V => Kills a.1 a.2 := by
  classical
  have h : Partrec₂ fun (a : List (Word V) × Word V) j => Part.some (test a j) :=
    test_rec.to_comp.partrec.to₂
  refine (Partrec.rfind h).dom_re.of_eq fun a => ?_
  refine (Nat.rfind_dom' (p := fun j => Part.some (test a j))).trans ?_
  constructor
  · rintro ⟨j, hj, -⟩
    exact (test_exists_iff a.1 a.2).mp ⟨j, (Part.mem_some_iff.mp hj).symm⟩
  · intro hKill
    obtain ⟨j, hj⟩ := (test_exists_iff a.1 a.2).mpr hKill
    exact ⟨j, Part.mem_some_iff.mpr hj.symm, fun _ => trivial⟩

private theorem re_precomp {A B : Type} [Primcodable A] [Primcodable B]
    {q : B → Prop} (hq : REPred q) {f : A → B} (hf : Computable f) :
    REPred (q ∘ f) :=
  (show Partrec _ from hq).comp hf

set_option maxHeartbeats 900000 in
-- Keep the two variable word lists in one explicitly typed computable map.
omit [DecidableEq V] in
theorem compiler_kills_re (L : Program → List (Word V)) (w : Program → Word V)
    (hL : Computable L) (hw : Computable w) :
    REPred fun p => Kills (L p) (w p) := by
  let f (p : Program) : List (Word V) × Word V := (L p, w p)
  have hf : Computable f := hL.pair hw
  let q (a : List (Word V) × Word V) := Kills a.1 a.2
  have hq : REPred q := kills_re
  change REPred (q ∘ f)
  exact re_precomp hq hf

theorem exists_self_code {q : Program → Prop} (hq : REPred q) :
    ∃ p : Program, (p.eval 0).Dom ↔ q p := by
  have hs : Partrec fun p => Part.assert (q p) fun _ => Part.some (0 : ℕ) := by
    refine ((show Partrec _ from hq).map (Computable.const (0 : ℕ)).to₂).of_eq ?_
    intro p
    apply Part.ext
    intro n
    simp [Part.assert]
  have hp : Partrec₂ fun (p : Program) (_ : ℕ) => Part.assert (q p) fun _ =>
      Part.some (0 : ℕ) := (hs.comp Computable.fst).to₂
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.fixed_point₂ hp
  refine ⟨p, ?_⟩
  rw [hp]
  simp [Part.assert]

omit [DecidableEq V] in
/-- Exact self-code paradox: the program halts iff the central word in
its own compiled presentation is killed. Halting completeness forbids this. -/
theorem exists_nonhalting_mark_survives (L : Program → List (Word V))
    (w : Program → Word V) (hL : Computable L) (hw : Computable w)
    (hYes : ∀ p, (p.eval 0).Dom → ¬ Kills (L p) (w p)) :
    ∃ p : Program, ¬ (p.eval 0).Dom ∧ ¬ Kills (L p) (w p) := by
  obtain ⟨p, hp⟩ := exists_self_code (compiler_kills_re L w hL hw)
  have hn : ¬ (p.eval 0).Dom := fun hh => hYes p hh (hp.mp hh)
  exact ⟨p, hn, fun hkill => hn (hp.mpr hkill)⟩

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearDiagonal
