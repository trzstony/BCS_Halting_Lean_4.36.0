module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearWireGroup
import Mathlib.Tactic

/-! Exact algebraic representations of the actual numeric ternary rows
separate the marked element in their finite solution presentation. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearRowModel

open NonhyperlinearWireGroup NumericWireCode
open NonhyperlinearDiagonal (Kills relators)

variable {G : Type} [Group G]

structure Model (L : List RowCode) (f : Letter → G) : Prop where
  jSq : f none * f none = 1
  jNe : f none ≠ 1
  varSq : ∀ r ∈ L, ∀ v ∈ rowVars r, f v * f v = 1
  central : ∀ r ∈ L, ∀ v ∈ rowVars r, Commute (f none) (f v)
  comm01 : ∀ r ∈ L, Commute (f (some r.1)) (f (some r.2.1))
  comm02 : ∀ r ∈ L, Commute (f (some r.1)) (f (some r.2.2.1))
  comm12 : ∀ r ∈ L, Commute (f (some r.2.1)) (f (some r.2.2.1))
  prod : ∀ r ∈ L,
    f (some r.1) * (f (some r.2.1) * f (some r.2.2.1)) =
      if r.2.2.2.1 then f none else 1

private theorem lift_commutator (f : Letter → G) (g h : Letter) (hc : Commute (f g) (f h)) :
    FreeGroup.lift f (FreeGroup.mk (commutator g h)) = 1 := by
  simp only [NonhyperlinearWireGroup.commutator, FreeGroup.lift_mk, List.map_cons,
    Bool.cond_true, Bool.cond_false, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  calc
    f g * (f h * ((f g)⁻¹ * (f h)⁻¹)) = (f g * f h) * ((f g)⁻¹ * (f h)⁻¹) := by
      rw [mul_assoc]
    _ = 1 := by rw [hc.eq, ← mul_assoc, mul_assoc (f h), mul_inv_cancel, mul_one,
      mul_inv_cancel]

private theorem lift_square (f : Letter → G) (g : Letter) (hs : f g * f g = 1) :
    FreeGroup.lift f (FreeGroup.mk (square g)) = 1 := by
  simpa only [square, FreeGroup.lift_mk, List.map_cons, Bool.cond_true, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] using hs

private theorem lift_rowProduct (f : Letter → G) (L : List RowCode) (h : Model L f)
    (r : RowCode) (hr : r ∈ L) : FreeGroup.lift f (FreeGroup.mk (rowProduct r)) = 1 := by
  have hp := h.prod r hr
  cases hb : r.2.2.2.1
  · simpa [rowProduct, rowVars, hb, FreeGroup.lift_mk] using hp.trans (by simp [hb])
  · have he : f (some r.1) * (f (some r.2.1) * f (some r.2.2.1)) = f none := by
      simpa [hb] using hp
    simp only [rowProduct, rowVars, hb, ↓reduceIte, J, FreeGroup.lift_mk, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, Bool.cond_true, List.prod_cons,
      List.prod_nil, mul_one]
    rw [← mul_assoc (f (some r.2.1)), ← mul_assoc (f (some r.1)), he, h.jSq]

theorem lifts_words (L : List RowCode) (f : Letter → G) (h : Model L f) :
    ∀ w ∈ words L, FreeGroup.lift f (FreeGroup.mk w) = 1 := by
  intro w hw
  rw [words, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact lift_square f none h.jSq
  obtain ⟨r, hr, hh⟩ := List.mem_flatMap.mp hw
  simp only [rowRelators, List.mem_append, List.mem_singleton] at hh
  rcases hh with ((rfl | hc) | hs) | hj
  · exact lift_rowProduct f L h r hr
  · simp only [rowCommutators, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact lift_commutator f _ _ (h.comm01 r hr)
    · exact lift_commutator f _ _ (h.comm02 r hr)
    · exact lift_commutator f _ _ (h.comm12 r hr)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    exact lift_square f v (h.varSq r hr v hv)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
    exact lift_commutator f none v (h.central r hr v hv)

theorem mark_survives (L : List RowCode) (f : Letter → G) (h : Model L f) : marked L ≠ 1 := by
  intro hk
  have htr := (finiteJ_killed_iff L).mp hk
  have hR : ∀ r ∈ relators (words L), FreeGroup.lift f r = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact lifts_words L f h w hw
  let q := PresentedGroup.toGroup hR
  have hq : q (PresentedGroup.mk (relators (words L)) (FreeGroup.mk J)) = f none := by
    change FreeGroup.lift f (FreeGroup.mk J) = f none
    simp [J, FreeGroup.lift_mk]
  rw [show PresentedGroup.mk (relators (words L)) (FreeGroup.mk J) = 1 from htr,
    map_one] at hq
  exact h.jNe hq.symm

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearRowModel
