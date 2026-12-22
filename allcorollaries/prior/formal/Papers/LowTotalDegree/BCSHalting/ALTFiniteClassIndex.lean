module

public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.Finite

/-! Finite equivalence classes indexed by their physical members, with a
minimum-rank pivot in each class. Independent of the spectral construction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTFiniteClassIndex

variable {I K : Type*} (R : Setoid I)

abbrev Class := Quotient R

def classOf (i : I) : Class R := Quotient.mk R i

theorem classOf_eq_iff (i j : I) : classOf R i = classOf R j ↔ R.r i j :=
  ⟨Quotient.exact, Quotient.sound⟩

theorem classOf_surjective : Function.Surjective (classOf R) := Quotient.exists_rep

abbrev Members (c : Class R) := {i : I // classOf R i = c}

instance membersNonempty (c : Class R) : Nonempty (Members R c) := by
  obtain ⟨i, hi⟩ := classOf_surjective R c
  exact ⟨⟨i, hi⟩⟩

def classSize (c : Class R) : ℕ := Nat.card (Members R c)

abbrev Slot := Σ c : Class R, Fin (classSize R c)

variable [Finite I]

@[instance_reducible]
def classFintype : Fintype (Class R) := Fintype.ofFinite _

theorem classSize_pos (c : Class R) : 0 < classSize R c := Nat.card_pos

/-- Enumerate all physical members of this class, once each. -/
def slotsOf (c : Class R) : Fin (classSize R c) ≃ Members R c :=
  (Nat.equivFinOfCardPos (classSize_pos R c).ne').symm

/-- The per-class slot numbering exhausts the chosen carrier and does not
identify two physical members. -/
def slotsEquiv : Slot R ≃ I :=
  (Equiv.sigmaCongrRight fun c => slotsOf R c).trans (Equiv.sigmaFiberEquiv (classOf R))

def place (a : Slot R) : I := slotsEquiv R a

@[simp] theorem place_mk (c : Class R) (j : Fin (classSize R c)) :
    place R ⟨c, j⟩ = (slotsOf R c j).val := rfl

@[simp] theorem classOf_place (a : Slot R) : classOf R (place R a) = a.1 :=
  (slotsOf R a.1 a.2).property

theorem place_injective : Function.Injective (place R) := (slotsEquiv R).injective

theorem place_surjective : Function.Surjective (place R) := (slotsEquiv R).surjective

theorem sameClass_iff (a b : Slot R) : R.r (place R a) (place R b) ↔ a.1 = b.1 := by
  rw [← classOf_eq_iff, classOf_place, classOf_place]

theorem sameClass_iff_exists_slots (i j : I) :
    R.r i j ↔ ∃ (c : Class R) (a b : Fin (classSize R c)),
      place R ⟨c, a⟩ = i ∧ place R ⟨c, b⟩ = j := by
  constructor
  · intro h
    let c := classOf R i
    have hj : classOf R j = c := ((classOf_eq_iff R i j).2 h).symm
    exact ⟨c, (slotsOf R c).symm ⟨i, rfl⟩, (slotsOf R c).symm ⟨j, hj⟩,
      congrArg Subtype.val ((slotsOf R c).apply_symm_apply ⟨i, rfl⟩),
      congrArg Subtype.val ((slotsOf R c).apply_symm_apply ⟨j, hj⟩)⟩
  · rintro ⟨c, a, b, ha, hb⟩
    rw [← ha, ← hb, sameClass_iff]

/-- Include the slots as physical blocks in a larger indexing type. -/
def physical (e : I ↪ K) : Slot R ↪ K := (slotsEquiv R).toEmbedding.trans e

@[simp] theorem physical_apply (e : I ↪ K) (a : Slot R) : physical R e a = e (place R a) := rfl

theorem physical_injective (e : I ↪ K) : Function.Injective (physical R e) :=
  (physical R e).injective

theorem exists_physical_pair_iff (e : I ↪ K) (p q : K) :
    (∃ (c : Class R) (a b : Fin (classSize R c)),
      physical R e ⟨c, a⟩ = p ∧ physical R e ⟨c, b⟩ = q) ↔
    ∃ i j : I, e i = p ∧ e j = q ∧ R.r i j := by
  constructor
  · rintro ⟨c, a, b, ha, hb⟩
    exact ⟨place R ⟨c, a⟩, place R ⟨c, b⟩, ha, hb,
      (sameClass_iff R ⟨c, a⟩ ⟨c, b⟩).2 rfl⟩
  · rintro ⟨i, j, hi, hj, h⟩
    obtain ⟨c, a, b, ha, hb⟩ := (sameClass_iff_exists_slots R i j).1 h
    exact ⟨c, a, b, (congrArg e ha).trans hi, (congrArg e hb).trans hj⟩

theorem physical_pair_iff (e : I ↪ K) (i j : I) :
    (∃ (c : Class R) (a b : Fin (classSize R c)),
      physical R e ⟨c, a⟩ = e i ∧ physical R e ⟨c, b⟩ = e j) ↔ R.r i j := by
  rw [exists_physical_pair_iff]
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    obtain rfl := e.injective hp
    obtain rfl := e.injective hq
    exact h
  · exact fun h => ⟨i, j, rfl, rfl, h⟩

/-- A minimum weight member of any given finite class. Ties are harmless. -/
theorem exists_min_rank (rank : I → ℕ) (c : Class R) :
    ∃ i, classOf R i = c ∧ ∀ j, classOf R j = c → rank i ≤ rank j := by
  let A : Set I := {i | classOf R i = c}
  have h : A.Nonempty := classOf_surjective R c
  exact Set.exists_min_image A rank (Set.toFinite A) h

def representative (rank : I → ℕ) (c : Class R) : I :=
  Classical.choose (exists_min_rank R rank c)

@[simp] theorem classOf_representative (rank : I → ℕ) (c : Class R) :
    classOf R (representative R rank c) = c :=
  (Classical.choose_spec (exists_min_rank R rank c)).1

theorem representative_min (rank : I → ℕ) (c : Class R) (i : I)
    (hi : classOf R i = c) : rank (representative R rank c) ≤ rank i :=
  (Classical.choose_spec (exists_min_rank R rank c)).2 i hi

def classRank (rank : I → ℕ) (c : Class R) : ℕ := rank (representative R rank c)

theorem classRank_pos (rank : I → ℕ) (h : ∀ i, 0 < rank i) (c : Class R) :
    0 < classRank R rank c := h _

theorem classRank_le (rank : I → ℕ) {c : Class R} {i : I} (hi : classOf R i = c) :
    classRank R rank c ≤ rank i := representative_min R rank c i hi

theorem classRank_le_slot (rank : I → ℕ) (a : Slot R) :
    classRank R rank a.1 ≤ rank (place R a) := classRank_le R rank (classOf_place R a)

theorem rel_representative (rank : I → ℕ) (c : Class R) (j : Fin (classSize R c)) :
    R.r (representative R rank c) (place R ⟨c, j⟩) :=
  (classOf_eq_iff R _ _).1
    ((classOf_representative R rank c).trans (classOf_place R ⟨c, j⟩).symm)

/-- The actual slot occupied by the chosen minimum-rank member. -/
def representativeSlot (rank : I → ℕ) (c : Class R) : Fin (classSize R c) :=
  (slotsOf R c).symm ⟨representative R rank c, classOf_representative R rank c⟩

@[simp] theorem place_representativeSlot (rank : I → ℕ) (c : Class R) :
    place R ⟨c, representativeSlot R rank c⟩ = representative R rank c :=
  congrArg Subtype.val ((slotsOf R c).apply_symm_apply
    ⟨representative R rank c, classOf_representative R rank c⟩)

end Papers.LowTotalDegree.BCSHalting.ALTFiniteClassIndex
