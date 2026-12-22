module

public import Papers.LowTotalDegree.BCSHalting.FiniteGateGerms
public import Papers.LowTotalDegree.BCSHalting.FiniteClassModule
import Mathlib.Tactic

/-! Transfer the ring action on the corrected limiting code to uniform
class-level addition, composition and linearity laws on the actual gate
sets. The hypotheses concern arbitrary gate sequences, not fixed gates. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteGateActionLaws

open Filter FiniteCodeClasses FiniteCircuitGates FiniteGateGerms FiniteClassModule
open FourRelatorCompiler

variable {I : Type*} {l : Filter I} {S : I → Type*} {C : Type*}
variable [AddCommGroup C] [Module (ZMod 2) C] [∀ i, Finite (S i)]

local notation "Free" => FreeAlgebra (ZMod 2) Generator

abbrev Gate (T : Wang.TileSet) := {a : Free // a ∈ gateValues T}

theorem zero_mem (T : Wang.TileSet) : (0 : Free) ∈ gateValues T := by
  exact gateValue_mem T (e := .zero) (by simp [circuits])

theorem one_mem (T : Wang.TileSet) : (1 : Free) ∈ gateValues T := by
  exact gateValue_mem T (e := .one) (by simp [circuits])

theorem equation_mem (T : Wang.TileSet) (j : Fin 4) :
    (equations T j).polynomial ∈ gateValues T := by
  have h := gateValue_mem T
    (equation_nodes_mem T j (mem_nodes_self (normalize (equations T j))))
  rwa [eval_normalize] at h

theorem witness_mem (T : Wang.TileSet) : witness.polynomial ∈ gateValues T := by
  have h := gateValue_mem T (witness_nodes_mem T (mem_nodes_self (normalize witness)))
  rwa [eval_normalize] at h

/-- Every sequence over the actual gate lists represents an element of B. -/
def gateGerm (l : Filter I) (T : I → Wang.TileSet) (a : ∀ i, Gate (T i)) :
    gateSubring l (fun i => gateValues (T i)) :=
  ⟨(fun i => (a i).val : Germ l Free),
    gateGerm_mem l _ _ (Eventually.of_forall fun i => (a i).property)⟩

variable (D : Data l S C) (T : I → Wang.TileSet)

/-- Compatibility of the rounded coordinate operations with the exact
ring representation on the limiting code. This is the interface to the
rounded-sign construction, before any coordinate exactness is derived. -/
structure Transfer where
  op : ∀ i, Free → D.Class i → D.Class i
  limitOp : gateSubring l (fun i => gateValues (T i)) →+* Module.End (ZMod 2) C
  read_op : ∀ (a : ∀ i, Gate (T i)) (x : ∀ i, D.Class i),
    read D (fun i => op i (a i).val (x i)) = limitOp (gateGerm l T a) (read D x)

variable {D T} [l.NeBot] [∀ i, Nonempty (S i)]

theorem Transfer.eventually_zero_and_add (U : Transfer D T) (K : AddTransfer D) :
    ∀ᶠ i in l, ∀ a ∈ gateValues (T i),
      U.op i a (K.zero i) = K.zero i ∧
        ∀ x y, U.op i a (K.add i x y) = K.add i (U.op i a x) (U.op i a y) := by
  let _ (i : I) : Nonempty (Gate (T i)) := ⟨⟨0, zero_mem (T i)⟩⟩
  let _ (i : I) : Nonempty (D.Class i) := ⟨K.zero i⟩
  have hz : ∀ᶠ i in l, ∀ a : Gate (T i), U.op i a.val (K.zero i) = K.zero i := by
    apply eventually_all_of_sections
    intro a
    apply (eventually_eq_iff_read_eq D _ _).mpr
    rw [U.read_op a K.zero, K.read_zero, map_zero]
  have ha : ∀ᶠ i in l, ∀ p : Gate (T i) × D.Class i × D.Class i,
      U.op i p.1.val (K.add i p.2.1 p.2.2) =
        K.add i (U.op i p.1.val p.2.1) (U.op i p.1.val p.2.2) := by
    apply eventually_all_of_sections
    intro p
    apply (eventually_eq_iff_read_eq D _ _).mpr
    let a i := (p i).1
    let x i := (p i).2.1
    let y i := (p i).2.2
    change read D (fun i => U.op i (a i).val (K.add i (x i) (y i))) =
      read D (fun i => K.add i (U.op i (a i).val (x i)) (U.op i (a i).val (y i)))
    rw [U.read_op a, K.read_add, K.read_add, U.read_op a x, U.read_op a y, map_add]
  exact (hz.and ha).mono fun i hi a h =>
    ⟨hi.1 ⟨a, h⟩, fun x y => hi.2 (⟨a, h⟩, x, y)⟩

/-- Actual addition-gate or multiplication-gate values: all two children
and the output must be in the coordinate gate list. -/
abbrev RulePair (T : Wang.TileSet) (f : Free → Free → Free) :=
  {p : Gate T × Gate T // f p.1.val p.2.val ∈ gateValues T}

theorem Transfer.eventually_ring_gates (U : Transfer D T) (K : AddTransfer D) :
    ∀ᶠ i in l,
      (∀ x, U.op i 0 x = K.zero i) ∧
      (∀ x, U.op i 1 x = x) ∧
      (∀ p : RulePair (T i) (· + ·), ∀ x,
        U.op i (p.val.1.val + p.val.2.val) x =
          K.add i (U.op i p.val.1.val x) (U.op i p.val.2.val x)) ∧
      (∀ p : RulePair (T i) (· * ·), ∀ x,
        U.op i (p.val.1.val * p.val.2.val) x =
          U.op i p.val.1.val (U.op i p.val.2.val x)) := by
  let _ (i : I) : Nonempty (D.Class i) := ⟨K.zero i⟩
  let _ (i : I) : Nonempty (RulePair (T i) (· + ·)) :=
    ⟨⟨(⟨0, zero_mem (T i)⟩, ⟨0, zero_mem (T i)⟩), by simpa only [zero_add] using zero_mem (T i)⟩⟩
  let _ (i : I) : Nonempty (RulePair (T i) (· * ·)) :=
    ⟨⟨(⟨0, zero_mem (T i)⟩, ⟨0, zero_mem (T i)⟩), by simpa only [zero_mul] using zero_mem (T i)⟩⟩
  have h0 : ∀ᶠ i in l, ∀ x, U.op i 0 x = K.zero i := by
    apply eventually_all_of_sections
    intro x
    let a (i : I) : Gate (T i) := ⟨0, zero_mem (T i)⟩
    have hg : gateGerm l T a = 0 := rfl
    exact (eventually_eq_iff_read_eq D _ _).mpr (by
      change read D (fun i => U.op i (a i).val (x i)) = read D K.zero
      rw [U.read_op a x, hg, map_zero, LinearMap.zero_apply, K.read_zero])
  have h1 : ∀ᶠ i in l, ∀ x, U.op i 1 x = x := by
    apply eventually_all_of_sections
    intro x
    let a (i : I) : Gate (T i) := ⟨1, one_mem (T i)⟩
    have hg : gateGerm l T a = 1 := rfl
    exact (eventually_eq_iff_read_eq D _ _).mpr (by
      change read D (fun i => U.op i (a i).val (x i)) = read D x
      rw [U.read_op a x, hg, map_one, one_apply_eq_self])
  have hAdd : ∀ᶠ i in l, ∀ p : RulePair (T i) (· + ·) × D.Class i,
      U.op i (p.1.val.1.val + p.1.val.2.val) p.2 =
        K.add i (U.op i p.1.val.1.val p.2) (U.op i p.1.val.2.val p.2) := by
    apply eventually_all_of_sections
    intro p
    let a i := (p i).1.val.1
    let b i := (p i).1.val.2
    let c (i : I) : Gate (T i) := ⟨(a i).val + (b i).val, (p i).1.property⟩
    let x i := (p i).2
    have hg : gateGerm l T c = gateGerm l T a + gateGerm l T b := rfl
    apply (eventually_eq_iff_read_eq D _ _).mpr
    change read D (fun i => U.op i (c i).val (x i)) =
      read D (fun i => K.add i (U.op i (a i).val (x i)) (U.op i (b i).val (x i)))
    rw [U.read_op c x, hg, map_add, LinearMap.add_apply, K.read_add, U.read_op a x, U.read_op b x]
  have hMul : ∀ᶠ i in l, ∀ p : RulePair (T i) (· * ·) × D.Class i,
      U.op i (p.1.val.1.val * p.1.val.2.val) p.2 =
        U.op i p.1.val.1.val (U.op i p.1.val.2.val p.2) := by
    apply eventually_all_of_sections
    intro p
    let a i := (p i).1.val.1
    let b i := (p i).1.val.2
    let c (i : I) : Gate (T i) := ⟨(a i).val * (b i).val, (p i).1.property⟩
    let x i := (p i).2
    have hg : gateGerm l T c = gateGerm l T a * gateGerm l T b := rfl
    apply (eventually_eq_iff_read_eq D _ _).mpr
    change read D (fun i => U.op i (c i).val (x i)) =
      read D (fun i => U.op i (a i).val (U.op i (b i).val (x i)))
    rw [U.read_op c x, hg, map_mul, mul_apply_eq_comp, U.read_op a, U.read_op b x]
  filter_upwards [h0, h1, hAdd, hMul] with i h0i h1i hai hmi
  exact ⟨h0i, h1i, fun p x => hai (p, x), fun p x => hmi (p, x)⟩

end Papers.LowTotalDegree.BCSHalting.FiniteGateActionLaws
