module

public import Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max

/-! A computable choice of affine parametrization: take the first two
distinct points in the line under the base-q numeric order of the fixed
finite field labels. This uses no dimension-dependent choice oracle. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CanonicalVerifierLines

open LocalVerifierSampler ThreeVariableVerifierCore

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

theorem line_card (l : Line F n) : l.val.card = Fintype.card F := by
  rw [← LocalVerifierSampler.line_eq l, EndToEnd.card_line (direction_ne_zero l)]

variable {q : ℕ} (e : F ≃ Fin q)

def pointLabel : (Fin n → F) ≃ Fin (q ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) e).trans finFunctionFinEquiv

def labeledLine (l : Line F n) : Finset (Fin (q ^ n)) :=
  l.val.map (pointLabel (n := n) e).toEmbedding

theorem labeledLine_card (l : Line F n) : (labeledLine e l).card = Fintype.card F := by
  rw [labeledLine, Finset.card_map, line_card]

theorem labeledLine_nonempty (l : Line F n) : (labeledLine e l).Nonempty := by
  apply Finset.card_pos.mp
  rw [labeledLine_card]
  exact Fintype.card_pos

def first (l : Line F n) : Fin (q ^ n) :=
  (labeledLine e l).min' (labeledLine_nonempty e l)

theorem first_mem (l : Line F n) : first e l ∈ labeledLine e l := Finset.min'_mem _ _

theorem rest_nonempty (l : Line F n) : ((labeledLine e l).erase (first e l)).Nonempty := by
  apply Finset.card_pos.mp
  rw [Finset.card_erase_of_mem (first_mem e l), labeledLine_card]
  have hc := Fintype.one_lt_card (α := F)
  omega

def second (l : Line F n) : Fin (q ^ n) :=
  ((labeledLine e l).erase (first e l)).min' (rest_nonempty e l)

theorem second_mem_erase (l : Line F n) : second e l ∈ (labeledLine e l).erase (first e l) :=
  Finset.min'_mem _ _

def base (l : Line F n) : Fin n → F := (pointLabel e).symm (first e l)

def step (l : Line F n) : Fin n → F := (pointLabel e).symm (second e l) - base e l

theorem base_mem (l : Line F n) : base e l ∈ l.val :=
  Finset.mem_map_equiv.mp (first_mem e l)

theorem second_mem (l : Line F n) : (pointLabel e).symm (second e l) ∈ l.val :=
  Finset.mem_map_equiv.mp (Finset.mem_erase.mp (second_mem_erase e l)).2

theorem step_ne_zero (l : Line F n) : step e l ≠ 0 := by
  intro h
  exact (Finset.mem_erase.mp (second_mem_erase e l)).1
    ((pointLabel e).symm.injective (sub_eq_zero.mp h))

theorem line_eq (l : Line F n) : EndToEnd.line (base e l) (step e l) = l.val := by
  conv_rhs => rw [← LocalVerifierSampler.line_eq l]
  symm
  apply EndToEnd.line_eq (direction_ne_zero l)
  · exact Ne.symm (sub_ne_zero.mp (step_ne_zero e l))
  · rw [LocalVerifierSampler.line_eq]
    exact base_mem e l
  · rw [LocalVerifierSampler.line_eq]
    exact second_mem e l

def point (l : Line F n) (z : F) : Fin n → F :=
  base e l + z • step e l

theorem point_injective (l : Line F n) : Function.Injective (point e l) :=
  EndToEnd.line_inj (step_ne_zero e l)

def address (l : Line F n) (a : Index F) :
    ((Fin n → F) × TraceIndex F) ⊕ TraceIndex F :=
  if h : a.val.1 = 0 then .inr ⟨a.val.2, fun hw => a.property (Prod.ext h hw)⟩
  else .inl (point e l (a.val.2 / a.val.1), ⟨a.val.1, h⟩)

theorem address_injective (l : Line F n) : Function.Injective (address e l) := by
  intro a b hab
  by_cases ha : a.val.1 = 0 <;> by_cases hb : b.val.1 = 0
  · have h : a.val.2 = b.val.2 := by
      have hh := Sum.inr.inj (by simpa only [address, dite_eq_left ha, dite_eq_left hb] using hab)
      exact congrArg Subtype.val hh
    exact Subtype.ext (Prod.ext (ha.trans hb.symm) h)
  · simp [address, ha, hb] at hab
  · simp [address, ha, hb] at hab
  · have hh : (point e l (a.val.2 / a.val.1), (⟨a.val.1, ha⟩ : TraceIndex F)) =
        (point e l (b.val.2 / b.val.1), ⟨b.val.1, hb⟩) :=
      Sum.inl.inj (by simpa only [address, dite_eq_right ha, dite_eq_right hb] using hab)
    have hr : a.val.1 = b.val.1 := congrArg (fun x => x.2.val) hh
    have hw := point_injective e l (congrArg Prod.fst hh)
    rw [← hr] at hw
    exact Subtype.ext (Prod.ext hr ((div_left_inj₀ ha).mp hw))

def equation {V : Type} [CharP F 2] (l : Line F n) (p : DistinctPair F)
    (tag : ((Fin n → F) × TraceIndex F) ⊕ TraceIndex F → V) : Equation V :=
  (tag ∘ address e l ∘ entry p, false)

theorem equation_injective {V : Type} [CharP F 2] (l : Line F n) (p : DistinctPair F)
    {tag : ((Fin n → F) × TraceIndex F) ⊕ TraceIndex F → V} (ht : Function.Injective tag) :
    Function.Injective (equation e l p tag).1 :=
  ht.comp ((address_injective e l).comp (entry_injective p))

end Papers.LowTotalDegree.BCSHalting.CanonicalVerifierLines
