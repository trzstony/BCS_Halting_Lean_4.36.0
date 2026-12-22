module
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! A finite family of exact generated-group identities has simultaneous
eventual coordinate witnesses, with word lengths independent of the coordinate. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.GermWordCoverage
open Filter

def signed {A G : Type*} [Group G] (f : A → G) (x : A × Bool) : G :=
  if x.2 then (f x.1)⁻¹ else f x.1

def word {A G : Type*} [Group G] (f : A → G) (w : List (A × Bool)) : G :=
  (w.map (signed f)).prod

theorem word_inv {A G : Type*} [Group G] (f : A → G) (w : List (A × Bool)) :
    word f (w.reverse.map (fun x => (x.1, !x.2))) = (word f w)⁻¹ := by
  induction w with
  | nil => simp [word]
  | cons x w ih =>
    rw [List.reverse_cons, List.map_append]
    simp only [word, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢
    rw [ih]
    rcases x with ⟨a, b⟩
    cases b <;> simp [signed]

theorem exists_word {A G : Type*} [Group G] (f : A → G) {x : G}
    (hx : x ∈ Subgroup.closure (Set.range f)) : ∃ w, word f w = x := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨[(a, false)], by simp [word, signed]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨v, rfl⟩ := ihx
    obtain ⟨w, rfl⟩ := ihy
    exact ⟨v ++ w, by simp [word, List.prod_append]⟩
  | inv x hx ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨_, word_inv f w⟩

theorem word_coe {ι A G : Type*} [Group G] (ω : Filter ι) (f : A → ι → G)
    (w : List (A × Bool)) :
    word (fun a => (f a : Germ ω G)) w =
      ((fun k => word (fun a => f a k) w) : Germ ω G) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change signed (fun a => (f a : Germ ω G)) x *
      word (fun a => (f a : Germ ω G)) w = _
    rw [ih]
    rcases x with ⟨a, b⟩
    cases b <;> rfl

theorem exists_eventually_word {ι A G : Type*} [Group G] (ω : Filter ι)
    (f : A → ι → G) (g : ι → G)
    (hg : (g : Germ ω G) ∈ Subgroup.closure (Set.range fun a => (f a : Germ ω G))) :
    ∃ w : List (A × Bool), ∀ᶠ k in ω, word (fun a => f a k) w = g k := by
  obtain ⟨w, hw⟩ := exists_word _ hg
  rw [word_coe] at hw
  exact ⟨w, Germ.coe_eq.mp hw⟩

theorem simultaneous {ι A G J : Type*} [Group G] [Finite J] (ω : Filter ι)
    (f : A → ι → G) (g : J → ι → G)
    (hg : ∀ j, (g j : Germ ω G) ∈ Subgroup.closure (Set.range fun a => (f a : Germ ω G))) :
    ∃ w : J → List (A × Bool), ∀ᶠ k in ω, ∀ j, word (fun a => f a k) (w j) = g j k := by
  classical
  choose w hw using fun j => exists_eventually_word ω f (g j) (hg j)
  exact ⟨w, Filter.eventually_all.mpr hw⟩


theorem eventually_supported {ι A : Type*} (ω : Filter ι) (available : ι → Set A)
    (ha : ∀ a, ∀ᶠ k in ω, a ∈ available k) (w : List (A × Bool)) :
    ∀ᶠ k in ω, ∀ x ∈ w, x.1 ∈ available k := by
  induction w with
  | nil => exact Eventually.of_forall (by simp)
  | cons x w ih =>
    filter_upwards [ha x.1, ih] with k hx hw
    simpa only [List.forall_mem_cons] using And.intro hx hw

/-- Every word in one finite family eventually uses only tests in the actual
coordinate list. The finitely many identities and availability checks hold
on the same eventual set. -/
theorem simultaneous_supported {ι A G J : Type*} [Group G] [Finite J] (ω : Filter ι)
    (available : ι → Set A) (ha : ∀ a, ∀ᶠ k in ω, a ∈ available k)
    (f : A → ι → G) (g : J → ι → G)
    (hg : ∀ j, (g j : Germ ω G) ∈ Subgroup.closure (Set.range fun a => (f a : Germ ω G))) :
    ∃ w : J → List (A × Bool), ∀ᶠ k in ω, ∀ j,
      word (fun a => f a k) (w j) = g j k ∧ ∀ x ∈ w j, x.1 ∈ available k := by
  obtain ⟨w, hw⟩ := simultaneous ω f g hg
  refine ⟨w, ?_⟩
  have hs := Filter.eventually_all.mpr (fun j => eventually_supported ω available ha (w j))
  filter_upwards [hw, hs] with k hg hh j
  exact ⟨hg j, hh j⟩

end Papers.LowTotalDegree.BCSHalting.GermWordCoverage
