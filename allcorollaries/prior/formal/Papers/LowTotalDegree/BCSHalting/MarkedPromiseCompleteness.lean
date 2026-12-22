module

public import Papers.LowTotalDegree.BCSHalting.MarkedPresentationEndpoint
public import Papers.LowTotalDegree.BCSHalting.MarkedPermutationSearch
public import Mathlib.Computability.RE
import Mathlib.Tactic

/-! Uniform raw coding and promise completeness for marked finite quotients.
Relator order, inverse bits, marked word and rational tolerance are all unchanged
under finite alphabet reindexing. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.MarkedPromiseCompleteness

open MarkedPresentationEndpoint MarkedPermutationSearch
open HaltingGroupWitness (Word value value_cons)
open RationalSOSFreeGroupEvaluation (asFree)
open PrimitiveGaussianCodes (RatCode ratValue)
open UniversalTM0Pipeline (Program)
open PrecisionVerifierEndpoint (pinnedRank)
open MatrixMachineWitness (Letter)

def renameWord {I J : Type} (e : I → J) (w : Word I) : Word J :=
  w.map fun l => (e l.1, l.2)

private theorem value_renameWord {I J G : Type} [Group G] (e : I → J) (f : J → G)
    (w : Word I) : value f (renameWord e w) = value (f ∘ e) w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i,b⟩ := l
    change value f ((e i,b) :: renameWord e w) = value (f ∘ e) ((i,b) :: w)
    rw [value_cons, value_cons, ih]; rfl

private theorem quotient_rename {I J : Type} (e : I ≃ J) (L : List (Word I)) (w : Word I)
    (h : FiniteQuotient L w) : FiniteQuotient (L.map (renameWord e)) (renameWord e w) := by
  obtain ⟨Q, hGroup, hFinite, φ, _, hn⟩ := h
  let := hGroup
  let := hFinite
  let f : J → Q := fun j => φ (PresentedGroup.of (e.symm j))
  have hf : f ∘ e = fun i => φ (PresentedGroup.of i) := by
    funext i
    simp [f]
  have he (v : Word I) : value f (renameWord e v) = φ (marked L v) := by
    rw [value_renameWord, hf, quotient_evaluates]
  apply quotient_of_assignment _ _ f
  · rintro _ hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    have hr₁ : asFree r ∈ relatorSet L := ⟨r, hr', rfl⟩
    rw [he, marked, PresentedGroup.one_of_mem hr₁, map_one]
  · rwa [he]

private theorem obstruction_rename {I J : Type} (e : I ≃ J) (L : List (Word I)) (w : Word I)
    (d : ℚ) (h : TracialObstruction L w d) :
    TracialObstruction (L.map (renameWord e)) (renameWord e w) d := by
  intro m _ _ _ f hf
  rw [value_renameWord]
  apply h (f ∘ e)
  intro r hr
  rw [← value_renameWord]
  exact hf _ (List.mem_map_of_mem hr)

private theorem renameWord_rec {I J : Type} [Primcodable I] [Primcodable J]
    {e : I → J} (he : Primrec e) : Primrec (renameWord e) :=
  Primrec.list_map Primrec.id
    (((he.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂)

private theorem equivalence_rec {I : Type} [Primcodable I] {k : ℕ}
    (e : I ≃ Fin k) : Primrec e := by
  classical
  let xs := List.ofFn e.symm
  have hn : xs.Nodup := List.nodup_ofFn_ofInjective e.symm.injective
  have hx (i : I) : xs.idxOf i = (e i).val := by
    have hib : (e i).val < xs.length := by simp [xs]
    have h := hn.idxOf_getElem (e i).val hib
    have hj : xs[(e i).val]'hib = i := by
      change (List.ofFn e.symm)[(e i).val]'hib = i
      rw [List.getElem_ofFn]
      exact e.symm_apply_apply i
    rw [hj] at h
    exact h
  apply Primrec.encode_iff.mp
  exact (Primrec.list_idxOf₁ xs).of_eq (fun i => hx i)

abbrev Raw := InstanceCode × RatCode

def TypedInput (a : Raw) (L : List (Word (Fin a.1.1))) (w : Word (Fin a.1.1)) : Prop :=
  a.1.2 = (L.map encodeWord, encodeWord w)

def Yes (a : Raw) : Prop :=
  0 < ratValue a.2 ∧ ∃ (L : List (Word (Fin a.1.1))) (w : Word (Fin a.1.1)),
    TypedInput a L w ∧ FiniteQuotient L w

def No (a : Raw) : Prop :=
  0 < ratValue a.2 ∧ ∃ (L : List (Word (Fin a.1.1))) (w : Word (Fin a.1.1)),
    TypedInput a L w ∧ TracialObstruction L w (ratValue a.2)

def Accepts (a : Raw) : Prop := ∃ p : Cert, check a.1 p = true

theorem accepts_re : REPred Accepts := by
  unfold Accepts REPred
  exact (show Partrec _ from re_checked_certificate).comp Computable.fst

theorem accepts_of_yes {a : Raw} (h : Yes a) : Accepts a := by
  obtain ⟨_, L, w, hh, hq⟩ := h
  have he : a.1 = (a.1.1, L.map encodeWord, encodeWord w) := by
    exact Prod.ext rfl hh
  unfold Accepts
  rw [he]
  exact (check_exists_iff L w).2 hq

theorem rejects_of_no {a : Raw} (h : No a) : ¬ Accepts a := by
  obtain ⟨hd, L, w, hh, hN⟩ := h
  have he : a.1 = (a.1.1, L.map encodeWord, encodeWord w) := by
    exact Prod.ext rfl hh
  unfold Accepts
  rw [he]
  intro hA
  exact finite_quotient_not_tracial_obstruction L w hd.le ((check_exists_iff L w).1 hA) hN

def serialize {I : Type} {k : ℕ} (e : I ≃ Fin k)
    (L : List (Word I)) (w : Word I) (d : RatCode) : Raw :=
  ((k, (L.map (renameWord e)).map encodeWord, encodeWord (renameWord e w)), d)

private theorem serialize_rec {I : Type} [Primcodable I] {k : ℕ}
    (e : I ≃ Fin k) :
    Primrec fun a : List (Word I) × (Word I × RatCode) => serialize e a.1 a.2.1 a.2.2 := by
  have hc := (encodeWord_rec k).comp (renameWord_rec (equivalence_rec e))
  have hL : Primrec fun a : List (Word I) × (Word I × RatCode) =>
      a.1.map (encodeWord ∘ renameWord e) :=
    Primrec.list_map Primrec.fst ((hc.comp Primrec.snd).to₂)
  have ho := ((Primrec.const k).pair
    (hL.pair (hc.comp (Primrec.fst.comp Primrec.snd)))).pair (Primrec.snd.comp Primrec.snd)
  simpa only [serialize, List.map_map] using ho

def Reduction {A : Type} [Primcodable A] (p : A → Prop) : Prop :=
  ∃ f : A → Raw, Computable f ∧ ∀ x,
    (p x → Yes (f x)) ∧ (¬ p x → No (f x))

private theorem reduction_of_emitter {A I : Type} [Primcodable A] [Primcodable I]
    {k : ℕ} (e : I ≃ Fin k) {p : A → Prop}
    (o : A → List (Word I) × (Word I × RatCode)) (hc : Computable o)
    (ho : ∀ a, 0 < ratValue (o a).2.2 ∧
      (p a → FiniteQuotient (o a).1 (o a).2.1) ∧
      (¬ p a → TracialObstruction (o a).1 (o a).2.1 (ratValue (o a).2.2))) :
    Reduction p := by
  refine ⟨fun a => serialize e (o a).1 (o a).2.1 (o a).2.2,
    (serialize_rec e).to_comp.comp hc, ?_⟩
  intro a
  obtain ⟨hd, hy, hn⟩ := ho a
  refine ⟨fun hp => ⟨hd, _, _, rfl, quotient_rename e _ _ (hy hp)⟩,
    fun hp => ⟨hd, _, _, rfl, obstruction_rename e _ _ _ (hn hp)⟩⟩

theorem halt_reduction : Reduction (fun p : Program => (p.eval 0).Dom) := by
  obtain ⟨o, hc, ho⟩ := exists_universal_group_reduction
  exact reduction_of_emitter (Fintype.equivFin (Letter (pinnedRank + 1))) o hc ho

private theorem re_to_halt {A : Type} [Primcodable A] {p : A → Prop} (h : REPred p) :
    ∃ f : A → Program, Computable f ∧ ∀ a, ((f a).eval 0).Dom ↔ p a := by
  have hn : Nat.Partrec fun m : ℕ =>
      Part.bind (↑(Encodable.decode (α := A) m.unpair.1)) fun x =>
        (Part.assert (p x) fun _ => Part.some ()).map Encodable.encode := by
    have hk : Partrec fun m : ℕ => Part.bind (↑(Encodable.decode (α := A) m.unpair.1))
        fun x => (Part.assert (p x) fun _ => Part.some ()).map Encodable.encode :=
      (Partrec.nat_iff.2 h).comp (Primrec.fst.comp Primrec.unpair).to_comp
    exact Partrec.nat_iff.1 hk
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hn
  refine ⟨fun a => Nat.Partrec.Code.curry c (Encodable.encode a),
    Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.encode, ?_⟩
  intro a
  rw [Nat.Partrec.Code.eval_curry, hc]
  simp [Part.assert]

/-- The exact promise is RE-complete under total computable many-one reductions. -/
theorem marked_promise_re_complete :
    REPred Accepts ∧ (∀ a, Yes a → Accepts a) ∧ (∀ a, No a → ¬ Accepts a) ∧
      ∀ {A : Type} [Primcodable A] {p : A → Prop}, REPred p → Reduction p := by
  refine ⟨accepts_re, fun _ => accepts_of_yes, fun _ => rejects_of_no, ?_⟩
  intro A _ p hp
  obtain ⟨f, hf, he⟩ := re_to_halt hp
  obtain ⟨e, hc, h⟩ := halt_reduction
  refine ⟨e ∘ f, hc.comp hf, fun a => ?_⟩
  exact ⟨fun ha => (h (f a)).1 ((he a).mpr ha),
    fun hn => (h (f a)).2 (fun hd => hn ((he a).mp hd))⟩

end Papers.LowTotalDegree.BCSHalting.MarkedPromiseCompleteness
