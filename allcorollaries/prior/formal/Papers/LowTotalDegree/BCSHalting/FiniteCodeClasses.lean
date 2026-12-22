module

public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Filter.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite-class extraction in §7. The inputs are the sequence-level
correction/separation and liftability assertions, not the uniform finite
conclusions. All tests below range over every choice of sequence, so no
upper bound on the size or growth of the coordinate lists is assumed. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteCodeClasses

open Filter

variable {I : Type*} {S : I → Type*} {C : Type*}

/-- If all sequences of witnesses eventually pass, then all witnesses
pass simultaneously on a large set. The finite sets can vary with the
coordinate and need not have bounded cardinality. -/
theorem eventually_all_of_sections (l : Filter I) [∀ i, Nonempty (S i)]
    (P : ∀ i, S i → Prop) (h : ∀ a : ∀ i, S i, ∀ᶠ i in l, P i (a i)) :
    ∀ᶠ i in l, ∀ a, P i a := by
  classical
  let a (i : I) : S i :=
    if hi : ∀ x, P i x then Classical.choice inferInstance
    else (not_forall.mp hi).choose
  exact (h a).mono fun i hi => by
    by_contra H
    exact (not_forall.mp H).choose_spec (by simpa only [a, dite_eq_right H] using hi)

/-- The low-defect lists after choosing the threshold `λ` in §7.
The two sequence-level separation implications are what the corrected
code with its distance gap supplies for the threshold relation. -/
structure Data (l : Filter I) (S : I → Type*) (C : Type*) where
  near : ∀ i, S i → S i → Prop
  near_refl : ∀ i x, near i x x
  defect : ∀ i, S i → ℝ
  correct : (∀ i, S i) → C
  near_of_correct_eq : ∀ a b, correct a = correct b → ∀ᶠ i in l, near i (a i) (b i)
  far_of_correct_ne : ∀ a b, correct a ≠ correct b → ∀ᶠ i in l, ¬ near i (a i) (b i)
  lift : ∀ c : C, ∃ a : ∀ i, S i, correct a = c ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, defect i (a i) < ε

namespace Data

variable {l : Filter I} (D : Data l S C)

theorem eventually_near_iff [NeBot l] (a b : ∀ i, S i) :
    (∀ᶠ i in l, D.near i (a i) (b i)) ↔ D.correct a = D.correct b := by
  refine ⟨fun hn => ?_, D.near_of_correct_eq a b⟩
  by_contra h
  obtain ⟨i, hi, hj⟩ := (hn.and (D.far_of_correct_ne a b h)).exists
  exact hj hi

/-- Separation forces the finite-coordinate threshold relation to be an
equivalence relation on a single large set, simultaneously on all triples. -/
theorem eventually_equivalence [∀ i, Nonempty (S i)] :
    ∀ᶠ i in l, Equivalence (D.near i) := by
  classical
  have hs : ∀ᶠ i in l, ∀ p : S i × S i, D.near i p.1 p.2 → D.near i p.2 p.1 := by
    apply eventually_all_of_sections
    intro p
    let a i := (p i).1
    let b i := (p i).2
    by_cases h : D.correct a = D.correct b
    · exact (D.near_of_correct_eq b a h.symm).mono fun _ ht _ => ht
    · exact (D.far_of_correct_ne a b h).mono fun _ ht hn => (ht hn).elim
  have ht : ∀ᶠ i in l, ∀ p : S i × S i × S i,
      D.near i p.1 p.2.1 → D.near i p.2.1 p.2.2 → D.near i p.1 p.2.2 := by
    apply eventually_all_of_sections
    intro p
    let a i := (p i).1
    let b i := (p i).2.1
    let c i := (p i).2.2
    by_cases hab : D.correct a = D.correct b
    · by_cases hbc : D.correct b = D.correct c
      · exact (D.near_of_correct_eq a c (hab.trans hbc)).mono fun _ hh _ _ => hh
      · exact (D.far_of_correct_ne b c hbc).mono fun _ hh _ hn => (hh hn).elim
    · exact (D.far_of_correct_ne a b hab).mono fun _ hh hn _ => (hh hn).elim
  exact (hs.and ht).mono fun i hi =>
    ⟨D.near_refl i, fun {a b} => hi.1 (a, b), fun {a b c} => hi.2 (a, b, c)⟩

/-- Fill in the finitely irrelevant coordinates with equality. On the
large set this is precisely the genuine threshold equivalence. -/
noncomputable def coordinateSetoid (i : I) : Setoid (S i) := by
  classical
  exact if h : Equivalence (D.near i) then ⟨D.near i, h⟩ else ⟨Eq, eq_equivalence⟩

abbrev Class (i : I) := Quotient (D.coordinateSetoid i)

theorem rel_iff_near (i : I) (h : Equivalence (D.near i)) (a b : S i) :
    (D.coordinateSetoid i).r a b ↔ D.near i a b := by
  classical
  unfold coordinateSetoid
  rw [dite_eq_left h]
  rfl

theorem eventual_quotient_eq_iff_correct [l.NeBot] [∀ i, Nonempty (S i)] (a b : ∀ i, S i) :
    (∀ᶠ i in l, (⟦a i⟧ : D.Class i) = ⟦b i⟧) ↔ D.correct a = D.correct b := by
  rw [← D.eventually_near_iff a b]
  constructor
  · intro h
    exact (D.eventually_equivalence.and h).mono fun i hi =>
      (D.rel_iff_near i hi.1 _ _).mp (Quotient.exact hi.2)
  · intro h
    exact (D.eventually_equivalence.and h).mono fun i hi =>
      Quotient.sound ((D.rel_iff_near i hi.1 _ _).mpr hi.2)

/-- Choose a representative that minimizes defect in its finite class,
including at coordinates where the fallback equality setoid is used. -/
theorem exists_minimum [∀ i, Finite (S i)] {i : I} (a : D.Class i) :
    ∃ x : S i, (⟦x⟧ : D.Class i) = a ∧
      ∀ y : S i, (⟦y⟧ : D.Class i) = a → D.defect i x ≤ D.defect i y := by
  let A : Set (S i) := {x | (⟦x⟧ : D.Class i) = a}
  have hA : A.Nonempty := ⟨a.out, Quotient.out_eq a⟩
  exact Set.exists_min_image A (D.defect i) (Set.toFinite A) hA

noncomputable def minRepresentative [∀ i, Finite (S i)] {i : I} (a : D.Class i) : S i :=
  (D.exists_minimum a).choose

theorem minRepresentative_class [∀ i, Finite (S i)] {i : I} (a : D.Class i) :
    (⟦D.minRepresentative a⟧ : D.Class i) = a :=
  (D.exists_minimum a).choose_spec.1

theorem minRepresentative_le [∀ i, Finite (S i)] {i : I} (a : D.Class i)
    (b : S i) (hb : (⟦b⟧ : D.Class i) = a) :
    D.defect i (D.minRepresentative a) ≤ D.defect i b :=
  (D.exists_minimum a).choose_spec.2 b hb

/-- The maximal defect of the chosen representatives tends to zero
uniformly. A different offending class at each coordinate is permitted. -/
theorem defect_uniformly_vanishes [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ a : D.Class i, D.defect i (D.minRepresentative a) < ε := by
  let _ (i : I) : Nonempty (D.Class i) :=
    ⟨⟦Classical.choice (show Nonempty (S i) from inferInstance)⟧⟩
  apply eventually_all_of_sections
  intro a
  let r (i : I) := D.minRepresentative (a i)
  obtain ⟨b, hb, hbε⟩ := D.lift (D.correct r)
  have hNear := D.near_of_correct_eq r b hb.symm
  filter_upwards [D.eventually_equivalence, hNear, hbε ε hε] with i hi hn hsmall
  have heq : (⟦r i⟧ : D.Class i) = ⟦b i⟧ := Quotient.sound ((D.rel_iff_near i hi _ _).mpr hn)
  have hm := D.minRepresentative_le (a i) (b i) (heq.symm.trans (D.minRepresentative_class _))
  exact hm.trans_lt hsmall

/-- The germ equivalence of the coordinate classes. This is the algebraic
ultraproduct relation when the input filter is the chosen ultrafilter. -/
def eventualClassSetoid : Setoid (∀ i, D.Class i) where
  r a b := ∀ᶠ i in l, a i = b i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ => Eq.symm, fun h₁ h₂ => (h₁.and h₂).mono fun _ hi => hi.1.trans hi.2⟩

/-- Coordinate class sequences modulo eventual equality recover the exact
limiting code, rather than merely injecting into or approximating it. -/
noncomputable def classLimitEquiv [l.NeBot] [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] :
    Quotient D.eventualClassSetoid ≃ C := by
  let f (a : ∀ i, D.Class i) : C := D.correct fun i => D.minRepresentative (a i)
  have hf (a b : ∀ i, D.Class i) : (∀ᶠ i in l, a i = b i) ↔ f a = f b := by
    simpa only [f, D.minRepresentative_class] using
      D.eventual_quotient_eq_iff_correct
        (fun i => D.minRepresentative (a i)) (fun i => D.minRepresentative (b i))
  let F : Quotient D.eventualClassSetoid → C :=
    Quotient.lift f fun a b hab => (hf a b).mp (show ∀ᶠ i in l, a i = b i from hab)
  have hinj : Function.Injective F := by
    intro a b h
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound ((hf _ _).mpr h)
  have hsurj : Function.Surjective F := by
    intro c
    obtain ⟨a, ha, _⟩ := D.lift c
    let b (i : I) : D.Class i := ⟦a i⟧
    refine ⟨⟦b⟧, ?_⟩
    change f b = c
    have hcorrect := (D.eventual_quotient_eq_iff_correct
      (fun i => D.minRepresentative (b i)) a).mp
      (Eventually.of_forall fun i => D.minRepresentative_class (b i))
    exact hcorrect.trans ha
  exact Equiv.ofBijective F ⟨hinj, hsurj⟩

end Data
end Papers.LowTotalDegree.BCSHalting.FiniteCodeClasses
