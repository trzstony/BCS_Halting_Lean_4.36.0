module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseExactGroup
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic

/-! Identify the bounded-length presented group, on the actual distinct
nonzero generator subtype, with the binary vector group. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset CVYFullWordWalk

variable {k : ℕ}

def restrictRelator (S : Finset (Binary k)) (r : BaseWord k) : Word (↑S) :=
  r.filterMap fun a => if h : a.1 ∈ S then some (⟨a.1, h⟩, a.2) else none

def extendBaseAssignment {G : Type} [Group G] {S : Finset (Binary k)} (U : ↑S → G)
    (v : Binary k) : G :=
  if h : v ∈ S then U ⟨v, h⟩ else 1

theorem eval_restrictRelator {G : Type} [Group G] {S : Finset (Binary k)} (U : ↑S → G)
    (r : BaseWord k) : eval U (restrictRelator S r) = eval (extendBaseAssignment U) r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨v, b⟩
    by_cases hv : v ∈ S
    · have hh : restrictRelator S ((v, b) :: r) = (⟨v, hv⟩, b) :: restrictRelator S r := by
        simp [restrictRelator, hv]
      rw [hh]
      change signed U (⟨v, hv⟩, b) * eval U (restrictRelator S r) =
        signed (extendBaseAssignment U) (v, b) * eval (extendBaseAssignment U) r
      rw [ih]
      simp [signed, extendBaseAssignment, hv]
    · have hh : restrictRelator S ((v, b) :: r) = restrictRelator S r := by
        simp [restrictRelator, hv]
      rw [hh, ih]
      change eval (extendBaseAssignment U) r =
        signed (extendBaseAssignment U) (v, b) * eval (extendBaseAssignment U) r
      cases b <;> simp [signed, extendBaseAssignment, hv]

theorem eval_congr_on_letters {G : Type} [Group G] (U V : Binary k → G) (r : BaseWord k)
    (h : ∀ a ∈ r, U a.1 = V a.1) : eval U r = eval V r := by
  unfold eval
  congr 1
  exact List.map_congr_left (fun a ha => by simp only [signed, h a ha])

def restrictFree (S : Finset (Binary k)) (r : BaseWord k) : FreeGroup (↑S) :=
  FreeGroup.mk ((restrictRelator S r).map flip)

theorem lift_restrictFree {G : Type} [Group G] {S : Finset (Binary k)} (U : ↑S → G)
    (r : BaseWord k) : FreeGroup.lift U (restrictFree S r) = eval (extendBaseAssignment U) r := by
  rw [restrictFree, FreeGroup.lift_mk, ← eval_restrictRelator U]
  unfold eval
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  rcases a with ⟨v, b⟩
  cases b <;> rfl

def usesGenerators (S : Finset (Binary k)) (r : BaseWord k) : Prop :=
  ∀ a ∈ r, a.1 ∈ S

theorem vectorLetter_uses {S : Finset (Binary k)} (v : Binary k) (b : Bool)
    (h : v ≠ 0 → v ∈ S) : usesGenerators S (vectorLetter v b) := by
  intro a ha
  unfold vectorLetter at ha
  split at ha
  · exact (List.not_mem_nil ha).elim
  · rename_i hv
    have he : a = (v, b) := List.mem_singleton.mp ha
    rw [he]
    exact h hv

theorem usesGenerators_append {S : Finset (Binary k)} {r w : BaseWord k}
    (hr : usesGenerators S r) (hw : usesGenerators S w) : usesGenerators S (r ++ w) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hr a h
  · exact hw a h

theorem parityWord_uses {S : Finset (Binary k)} (a b c d : Binary k)
    (ha : a ≠ 0 → a ∈ S) (hb : b ≠ 0 → b ∈ S)
    (hc : c ≠ 0 → c ∈ S) (hd : d ≠ 0 → d ∈ S) :
    usesGenerators S (parityWord a b c d) :=
  usesGenerators_append (usesGenerators_append
    (usesGenerators_append (vectorLetter_uses b _ hb) (vectorLetter_uses a _ ha))
    (vectorLetter_uses c _ hc)) (vectorLetter_uses d _ hd)

theorem additionWord_uses {S : Finset (Binary k)} (a b c : Binary k)
    (ha : a ≠ 0 → a ∈ S) (hb : b ≠ 0 → b ∈ S) (hc : c ≠ 0 → c ∈ S) :
    usesGenerators S (additionWord a b c) :=
  usesGenerators_append (usesGenerators_append (vectorLetter_uses a _ ha)
    (vectorLetter_uses b _ hb))
    (vectorLetter_uses c _ hc)

theorem relationSet_uses (initial : Finset (Binary k)) {J : ℕ} (hJ : 1 ≤ J)
    (parity : Finset (BaseWord k)) (hp : ∀ r ∈ parity, usesGenerators (baseGenerators initial J) r)
    (r : BaseWord k) (hr : r ∈ relationSet initial J parity) :
    usesGenerators (baseGenerators initial J) r := by
  simp only [relationSet, mem_union] at hr
  rcases hr with ((((hp' | he) | hs) | hsq) | hc)
  · exact hp r hp'
  · obtain ⟨v, hv, h₁⟩ := mem_biUnion.mp he
    obtain ⟨i, _, rfl⟩ := mem_image.mp h₁
    apply additionWord_uses
    · intro hn
      exact mem_union_left _ (prefix_mem hv i.isLt.le hn)
    · exact fun _ => standard_mem_base initial hJ i
    · intro hn
      exact mem_union_left _ (prefix_mem hv (Nat.succ_le_of_lt i.isLt) hn)
  · obtain ⟨w, hw, h₁⟩ := mem_biUnion.mp hs
    obtain ⟨v, hv, h₂⟩ := mem_biUnion.mp h₁
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h₂
    have hweight := (mem_filter.mp hv).2
    have hlo : 2 ≤ weight v := hweight ▸ (mem_Icc.mp hw).1
    have hhi : weight v ≤ J := hweight ▸ (mem_Icc.mp hw).2.trans (min_le_left ..)
    apply additionWord_uses
    · exact fun _ => standard_mem_base initial hJ i
    · exact fun _ => split_mem_base hlo hhi hi
    · exact fun _ => mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hsq
    exact usesGenerators_append (vectorLetter_uses a _ (fun _ => ha))
      (vectorLetter_uses a _ (fun _ => ha))
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hc
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact usesGenerators_append (usesGenerators_append
      (usesGenerators_append (vectorLetter_uses a _ (fun _ => ha))
        (vectorLetter_uses b _ (fun _ => hb))) (vectorLetter_uses a _ (fun _ => ha)))
      (vectorLetter_uses b _ (fun _ => hb))

def basePresentedRelators (initial : Finset (Binary k)) (J : ℕ) (parity : Finset (BaseWord k)) :
    Set (FreeGroup (↑(baseGenerators initial J))) :=
  restrictFree (baseGenerators initial J) '' (relationSet initial J parity : Set (BaseWord k))

/-- The group generated by the exact bounded-length presentation,
provided the parity comparisons have valid labels and use its generators.
The prefix, split, square and commutator checks require no separate group
presentation assumption. -/
theorem basePresentedGroup_identification (initial : Finset (Binary k)) {J : ℕ} (hJ : 1 ≤ J)
    (parity : Finset (BaseWord k))
    (hvalid : ∀ r ∈ parity, eval (label k) r = 1)
    (hletters : ∀ r ∈ relationSet initial J parity, ∀ a ∈ r, a.1 ∈ baseGenerators initial J) :
    ∃ e : PresentedGroup (basePresentedRelators initial J parity) ≃* Multiplicative (Binary k),
      ∀ s, e (PresentedGroup.of s) = label k s.val := by
  let S := baseGenerators initial J
  let rels := basePresentedRelators initial J parity
  let V : ↑S → Multiplicative (Binary k) := fun a => label k a.val
  have hV (r : FreeGroup (↑S)) (hr : r ∈ rels) : FreeGroup.lift V r = 1 := by
    obtain ⟨w, hw, rfl⟩ := hr
    rw [lift_restrictFree]
    apply (eval_congr_on_letters (extendBaseAssignment V) (label k) w _).trans
      (relationSet_trivial initial J parity hvalid hw)
    intro a ha
    have hs : a.1 ∈ S := hletters w hw a ha
    rw [extendBaseAssignment, dite_eq_left hs]
  let p : PresentedGroup rels →* Multiplicative (Binary k) := PresentedGroup.toGroup hV
  let f : ↑S → PresentedGroup rels := PresentedGroup.of
  have hf₀ : extendBaseAssignment f 0 = 1 := by
    simp [S, extendBaseAssignment, zero_not_mem_base]
  have hfrel (r : BaseWord k) (hr : r ∈ relationSet initial J parity) :
      eval (extendBaseAssignment f) r = 1 := by
    rw [← lift_restrictFree]
    have h := PresentedGroup.one_of_mem (show restrictFree S r ∈ rels from ⟨r, hr, rfl⟩)
    have hf : FreeGroup.lift f = PresentedGroup.mk rels := by
      apply MonoidHom.ext
      intro x
      exact (FreeGroup.lift_unique (PresentedGroup.mk rels) (fun _ => rfl) (x := x)).symm
    rwa [hf]
  obtain ⟨b, hb⟩ := baseExactSolution initial hJ parity (extendBaseAssignment f) hf₀ hfrel
  have hpb (s : ↑S) : b (label k s.val) = PresentedGroup.of s := by
    have hh := hb s.val s.property
    simpa [extendBaseAssignment, s.property, f] using hh
  have hbp : b.comp p = MonoidHom.id (PresentedGroup rels) := by
    apply PresentedGroup.ext
    intro x
    rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    exact hpb x
  have hbp' : p.comp b = MonoidHom.id (Multiplicative (Binary k)) := by
    apply basisHom_ext
    intro i
    let s : ↑S := ⟨standard i, standard_mem_base initial hJ i⟩
    change p (b (label k s.val)) = label k s.val
    rw [hpb s, PresentedGroup.toGroup.of]
  let e : PresentedGroup rels ≃* Multiplicative (Binary k) :=
    { toFun := p
      invFun := b
      left_inv := fun x => DFunLike.congr_fun hbp x
      right_inv := fun x => DFunLike.congr_fun hbp' x
      map_mul' := p.map_mul }
  refine ⟨e, ?_⟩
  intro s
  change p (PresentedGroup.of s) = _
  exact PresentedGroup.toGroup.of hV (x := s)

end Papers.LowTotalDegree.BCSHalting.CVYBase
