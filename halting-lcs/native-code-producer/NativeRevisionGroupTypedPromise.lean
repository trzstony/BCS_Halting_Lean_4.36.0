import NativeRevisionGroupRawPromise
import NativeRevisionGroupFin

/-! Exact typed ordinal version of the raw-wire length-three promise. The
finite-group and tracial formulations use the same explicitly listed rows. -/
namespace HaltingLCS.NativeRevisionGroupSplit

open Papers.LowTotalDegree.BCSHalting
open SlofstraSixRows BaseRestrictionGap
open Turing.MultiTapeTM ComputableInPolyTime

def TypedValid (k : ℕ) (p : Wire) (R : List (Word (Fin p.1))) (m : Word (Fin p.1)) : Prop :=
  p.2 = (R.map wordNat,wordNat m) ∧
    (∀ r ∈ R, r.length ≤ k) ∧ (∃ j, m = [(j,false)])

def TypedYes (k : ℕ) (p : Wire) : Prop :=
  ∃ (R : List (Word (Fin p.1))) (m : Word (Fin p.1)),
    TypedValid k p R m ∧ finiteQuotient R m

def FinObstruction {n : ℕ} (R : List (Word (Fin n))) (m : Word (Fin n)) (α : ℚ) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (u : Fin n → U D),
    (∀ w ∈ R, hsDistance (ev u w) 1 ≤ (α : ℝ)) →
    hsDistance (ev u m) 1 < (1 : ℝ)/2

def TypedNo (k : ℕ) (α : ℚ) (p : Wire) : Prop :=
  ∃ (R : List (Word (Fin p.1))) (m : Word (Fin p.1)),
    TypedValid k p R m ∧ FinObstruction R m α

theorem typedValid_raw {k : ℕ} {p : Wire} {R : List (Word (Fin p.1))}
    {m : Word (Fin p.1)} (h : TypedValid k p R m) : WireValid k p := by
  obtain ⟨he,hR,hj⟩ := h
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  refine ⟨?_,?_,?_⟩
  · rw [he1]
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact ⟨by simpa [wordNat] using hR r hr,wordNat_valid r⟩
  · rw [he2]
    exact wordNat_valid m
  · obtain ⟨j,rfl⟩ := hj
    exact ⟨j.val,he2⟩

theorem rawValid_typed {k : ℕ} {p : Wire} (h : WireValid k p) :
    ∃ (R : List (Word (Fin p.1))) (m : Word (Fin p.1)), TypedValid k p R m := by
  obtain ⟨hR,hm,hj⟩ := h
  obtain ⟨R,he⟩ := exists_fin_rows _ (fun w hw => (hR w hw).2)
  let m := wordFin p.2.2 hm
  have hme : wordNat m = p.2.2 := wordNat_fin _ _
  refine ⟨R,m,Prod.ext he.symm hme.symm,?_,?_⟩
  · intro r hr
    have hh : wordNat r ∈ p.2.1 := he ▸ List.mem_map_of_mem hr
    simpa [wordNat] using (hR _ hh).1
  · obtain ⟨j,hj⟩ := hj
    have hjlt : j < p.1 := hm (j,false) (by simp [hj])
    refine ⟨⟨j,hjlt⟩,?_⟩
    apply wordNat_injective p.1
    rw [hme,hj]
    rfl

theorem typedYes_iff {k : ℕ} {p : Wire} : TypedYes k p ↔ RawYes k p := by
  constructor
  · rintro ⟨R,m,h,hq⟩
    refine ⟨typedValid_raw h,?_⟩
    have hr : p.2.1 = R.map wordNat := congrArg Prod.fst h.1
    have hm : p.2.2 = wordNat m := congrArg Prod.snd h.1
    rw [hr,hm]
    exact (fin_quotient_iff R m).mp hq
  · rintro ⟨h,hq⟩
    obtain ⟨R,m,h⟩ := rawValid_typed h
    refine ⟨R,m,h,(fin_quotient_iff R m).mpr ?_⟩
    have hr : p.2.1 = R.map wordNat := congrArg Prod.fst h.1
    have hm : p.2.2 = wordNat m := congrArg Prod.snd h.1
    rwa [← hr,← hm]

theorem fin_obstruction_iff {n : ℕ} (R : List (Word (Fin n))) (m : Word (Fin n)) (α : ℚ) :
    FinObstruction R m α ↔ RawObstruction (n,R.map wordNat,wordNat m) α := by
  constructor
  · intro h D _ _ _ u hu
    rw [eval_nat]
    apply h
    intro r hr
    rw [← eval_nat]
    exact hu _ (List.mem_map_of_mem hr)
  · intro h D _ _ _ u hu
    have hh := h (extendFin u) (by
      intro r hr
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
      rw [eval_extend]
      exact hu _ hw)
    rwa [eval_extend] at hh

theorem typedNo_iff {k : ℕ} {p : Wire} {α : ℚ} : TypedNo k α p ↔ RawNo k α p := by
  constructor
  · rintro ⟨R,m,h,hq⟩
    refine ⟨typedValid_raw h,?_⟩
    -- Only raw word data, not the ordinal index type, needs rewriting.
    intro D _ _ _ u hu
    have hh : RawObstruction (p.1,R.map wordNat,wordNat m) α :=
      (fin_obstruction_iff R m α).mp hq
    have hrel : p.2.1 = R.map wordNat := congrArg Prod.fst h.1
    have hmark : p.2.2 = wordNat m := congrArg Prod.snd h.1
    rw [hmark]
    apply hh u
    intro r hr
    exact hu r (hrel.symm ▸ hr)
  · rintro ⟨h,hq⟩
    obtain ⟨R,m,h⟩ := rawValid_typed h
    refine ⟨R,m,h,(fin_obstruction_iff R m α).mpr ?_⟩
    intro D _ _ _ u hu
    have hrel : p.2.1 = R.map wordNat := congrArg Prod.fst h.1
    have hmark : p.2.2 = wordNat m := congrArg Prod.snd h.1
    rw [← hmark]
    apply hq
    intro r hr
    exact hu r (hrel ▸ hr)

theorem group_reduction_three_of_typed {X : Type} (enc : X ↪ List Bool)
    (P : X → Prop) (α : ℚ) (hα : 0 < α) (f : X → Wire)
    (hf : ComputableInPolyTime f enc encWire)
    (hs : ∀ x, (P x → TypedYes 5 (f x)) ∧ (¬ P x → TypedNo 5 α (f x))) :
    ComputableInPolyTime (shortenWire ∘ f) enc encWire ∧
      ∀ x, (P x → TypedYes 3 ((shortenWire ∘ f) x)) ∧
        (¬ P x → TypedNo 3 (α/3) ((shortenWire ∘ f) x)) := by
  refine ⟨shortenWire_polytime.comp hf,?_⟩
  intro x
  exact ⟨fun h => typedYes_iff.mpr (raw_yes_three (typedYes_iff.mp ((hs x).1 h))),
    fun h => typedNo_iff.mpr (raw_no_three hα.le (typedNo_iff.mp ((hs x).2 h)))⟩

#print axioms typedYes_iff
#print axioms typedNo_iff
#print axioms group_reduction_three_of_typed
end HaltingLCS.NativeRevisionGroupSplit
