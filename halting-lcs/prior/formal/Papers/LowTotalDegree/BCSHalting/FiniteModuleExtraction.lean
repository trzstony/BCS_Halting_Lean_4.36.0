module

public import Papers.LowTotalDegree.BCSHalting.FiniteGateActionLaws
public import Papers.LowTotalDegree.BCSHalting.FiniteCircuitWitness
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! The final finite-coordinate transfer in §7: class operations that
compute the exact limiting code and its algebra action produce genuine
finite binary modules satisfying all actual compiler gates. The
analytic construction of the limiting action is a separate input. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteModuleExtraction

open Filter FiniteCodeClasses FiniteClassModule FiniteCircuitGates FiniteGateActionLaws
open FourRelatorCompiler

local notation "Free" => FreeAlgebra (ZMod 2) Generator

/-- The ring-valued gate rules give every normalized circuit-node law. -/
private theorem node_of_gate_rules {R : Type} [Ring R]
    (T : Wang.TileSet) (φ : Free → R) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (ha : ∀ p : RulePair T (· + ·),
      φ (p.val.1.val + p.val.2.val) = φ p.val.1.val + φ p.val.2.val)
    (hm : ∀ p : RulePair T (· * ·),
      φ (p.val.1.val * p.val.2.val) = φ p.val.1.val * φ p.val.2.val) :
    ∀ e ∈ circuits T, nodeLaw (FreeAlgebra.ι (ZMod 2)) φ e := by
  intro e he
  cases e with
  | zero => exact h0
  | one => exact h1
  | gen _ => trivial
  | add a b =>
    let u := a.eval (FreeAlgebra.ι (ZMod 2))
    let w := b.eval (FreeAlgebra.ι (ZMod 2))
    have hu : u ∈ gateValues T := gateValue_mem T (circuits_closed T he
      (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_nodes_self a))))
    have hw : w ∈ gateValues T := gateValue_mem T (circuits_closed T he
      (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_nodes_self b))))
    have hp : u + w ∈ gateValues T := gateValue_mem T he
    exact ha ⟨(⟨u, hu⟩, ⟨w, hw⟩), hp⟩
  | mul a b =>
    let u := a.eval (FreeAlgebra.ι (ZMod 2))
    let w := b.eval (FreeAlgebra.ι (ZMod 2))
    have hu : u ∈ gateValues T := gateValue_mem T (circuits_closed T he
      (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_nodes_self a))))
    have hw : w ∈ gateValues T := gateValue_mem T (circuits_closed T he
      (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_nodes_self b))))
    have hp : u * w ∈ gateValues T := gateValue_mem T he
    exact hm ⟨(⟨u, hu⟩, ⟨w, hw⟩), hp⟩

private noncomputable def gateEnd {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Wang.TileSet) (op : Free → V → V)
    (hLinear : ∀ a ∈ gateValues T, op a 0 = 0 ∧
      ∀ x y, op a (x + y) = op a x + op a y) (a : Free) : Module.End (ZMod 2) V := by
  classical
  exact if h : a ∈ gateValues T then
      ({ toFun := op a
         map_zero' := (hLinear a h).1
         map_add' := (hLinear a h).2 } : V →+ V).toZModLinearMap 2
    else 0

private theorem gateEnd_apply {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Wang.TileSet) (op : Free → V → V)
    (hLinear : ∀ a ∈ gateValues T, op a 0 = 0 ∧
      ∀ x y, op a (x + y) = op a x + op a y)
    (a : Free) (ha : a ∈ gateValues T) (x : V) :
    gateEnd T op hLinear a x = op a x := by
  classical
  rw [gateEnd, dite_eq_left ha]
  rfl

private theorem exists_gateEnd {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Wang.TileSet) (op : Free → V → V)
    (hLinear : ∀ a ∈ gateValues T, op a 0 = 0 ∧
      ∀ x y, op a (x + y) = op a x + op a y) :
    ∃ φ : Free → Module.End (ZMod 2) V, ∀ a ∈ gateValues T, ∀ x, φ a x = op a x :=
  ⟨gateEnd T op hLinear, gateEnd_apply T op hLinear⟩

private theorem endomorphism_finite (V : Type) [Finite V] [AddCommGroup V]
    [Module (ZMod 2) V] : Finite (Module.End (ZMod 2) V) :=
  Finite.of_injective (fun t : Module.End (ZMod 2) V => (t : V → V)) DFunLike.coe_injective

private theorem endomorphism_gate_data {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Wang.TileSet) (op : Free → V → V)
    (φ : Free → Module.End (ZMod 2) V)
    (hφ : ∀ a ∈ gateValues T, ∀ x, φ a x = op a x)
    (h0 : ∀ x, op 0 x = 0) (h1 : ∀ x, op 1 x = x)
    (hAdd : ∀ p : RulePair T (· + ·), ∀ x,
      op (p.val.1.val + p.val.2.val) x = op p.val.1.val x + op p.val.2.val x)
    (hMul : ∀ p : RulePair T (· * ·), ∀ x,
      op (p.val.1.val * p.val.2.val) x = op p.val.1.val (op p.val.2.val x))
    (hKill : ∀ j x, op (equations T j).polynomial x = 0)
    (hDetect : ∃ x, op witness.polynomial x ≠ 0) :
    (∀ e ∈ circuits T, nodeLaw (FreeAlgebra.ι (ZMod 2)) φ e) ∧
      (∀ j, φ (equations T j).polynomial = 0) ∧ φ witness.polynomial ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply node_of_gate_rules T φ
    · apply LinearMap.ext
      intro x
      change φ 0 x = (0 : V)
      exact (hφ 0 (zero_mem T) x).trans (h0 x)
    · apply LinearMap.ext
      intro x
      change φ 1 x = x
      exact (hφ 1 (one_mem T) x).trans (h1 x)
    · intro p
      apply LinearMap.ext
      intro x
      rcases p with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
      change φ (a + b) x = φ a x + φ b x
      rw [hφ (a + b) h x, hφ a ha x, hφ b hb x]
      exact hAdd ⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩ x
    · intro p
      apply LinearMap.ext
      intro x
      rcases p with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
      change φ (a * b) x = φ a (φ b x)
      rw [hφ (a * b) h x, hφ b hb x, hφ a ha]
      exact hMul ⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩ x
  · intro j
    apply LinearMap.ext
    intro x
    change φ (equations T j).polynomial x = (0 : V)
    exact (hφ (equations T j).polynomial (equation_mem T j) x).trans (hKill j x)
  · obtain ⟨x, hx⟩ := hDetect
    intro h
    apply hx
    rw [← hφ witness.polynomial (witness_mem T) x, h]
    rfl

/-- Apply the genuine finite-witness transfer to one coordinate. -/
private theorem periodic_of_finite_gates {R : Type} [Ring R] [Algebra (ZMod 2) R] [Finite R]
    (T : Wang.TileSet) (φ : Free → R)
    (hg : ∀ e ∈ circuits T, nodeLaw (FreeAlgebra.ι (ZMod 2)) φ e)
    (hk : ∀ j, φ (equations T j).polynomial = 0) (hd : φ witness.polynomial ≠ 0) :
    Wang.HasDoublyPeriodicTiling T := by
  have h := FiniteCircuitWitness.eventually_periodic_of_gate_laws
    (pure ()) (fun _ => T) (fun _ => R) (fun _ => φ)
    (Eventually.of_forall fun _ => hg) (fun j => Eventually.of_forall fun _ => hk j)
    (Eventually.of_forall fun _ => hd)
  exact Filter.eventually_pure.mp h

/-- Exact operations on a single finite coordinate give a finite algebra
witness via its endomorphism ring. Only actual compiler gate laws are
needed; a gate map is not asserted to be a global homomorphism. -/
theorem coordinate_periodic_core {V : Type} [Finite V] [AddCommGroup V] [Module (ZMod 2) V]
    (T : Wang.TileSet) (op : Free → V → V)
    (hLinear : ∀ a ∈ gateValues T, op a 0 = 0 ∧
      ∀ x y, op a (x + y) = op a x + op a y)
    (h0 : ∀ x, op 0 x = 0) (h1 : ∀ x, op 1 x = x)
    (hAdd : ∀ p : RulePair T (· + ·), ∀ x,
      op (p.val.1.val + p.val.2.val) x = op p.val.1.val x + op p.val.2.val x)
    (hMul : ∀ p : RulePair T (· * ·), ∀ x,
      op (p.val.1.val * p.val.2.val) x = op p.val.1.val (op p.val.2.val x))
    (hKill : ∀ j x, op (equations T j).polynomial x = 0)
    (hDetect : ∃ x, op witness.polynomial x ≠ 0) :
    Wang.HasDoublyPeriodicTiling T := by
  let _ := endomorphism_finite V
  obtain ⟨φ, hφ⟩ := exists_gateEnd T op hLinear
  obtain ⟨hg, hk, hd⟩ := endomorphism_gate_data T op φ hφ h0 h1 hAdd hMul hKill hDetect
  exact periodic_of_finite_gates T φ hg hk hd

theorem coordinate_periodic {V : Type} [Finite V] (T : Wang.TileSet)
    (add : V → V → V) (zero : V) (hGroup : BinaryAddLaws add zero)
    (op : Free → V → V)
    (hLinear : ∀ a ∈ gateValues T, op a zero = zero ∧
      ∀ x y, op a (add x y) = add (op a x) (op a y))
    (h0 : ∀ x, op 0 x = zero) (h1 : ∀ x, op 1 x = x)
    (hAdd : ∀ p : RulePair T (· + ·), ∀ x,
      op (p.val.1.val + p.val.2.val) x = add (op p.val.1.val x) (op p.val.2.val x))
    (hMul : ∀ p : RulePair T (· * ·), ∀ x,
      op (p.val.1.val * p.val.2.val) x = op p.val.1.val (op p.val.2.val x))
    (hKill : ∀ j x, op (equations T j).polynomial x = zero)
    (hDetect : ∃ x, op witness.polynomial x ≠ zero) :
    Wang.HasDoublyPeriodicTiling T :=
  @coordinate_periodic_core V _ hGroup.addCommGroup hGroup.binaryModule T op
    hLinear h0 h1 hAdd hMul hKill hDetect

section Limit

variable {I : Type*} {l : Filter I} {S : I → Type} {C : Type*}
variable [l.NeBot] [AddCommGroup C] [Module (ZMod 2) C]
variable [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
variable (D : Data l S C) (T : I → Wang.TileSet)

noncomputable def equationGate (j : Fin 4) (i : I) : Gate (T i) :=
  ⟨(equations (T i) j).polynomial, equation_mem (T i) j⟩

noncomputable def witnessGate (i : I) : Gate (T i) := ⟨witness.polynomial, witness_mem (T i)⟩

omit [AddCommGroup C] [Module (ZMod 2) C] in
/-- The correction of minimizing representatives still hits every
limiting codeword. -/
theorem read_surjective : Function.Surjective (read D) := by
  intro c
  obtain ⟨a, ha, _⟩ := D.lift c
  let x (i : I) : D.Class i := ⟦a i⟧
  have hnear := (D.eventual_quotient_eq_iff_correct (fun i => D.minRepresentative (x i)) a).mp
    (Eventually.of_forall fun i => D.minRepresentative_class (x i))
  exact ⟨x, hnear.trans ha⟩

omit [l.NeBot] [AddCommGroup C] [Module (ZMod 2) C] in
theorem eventually_ne_of_read_ne (a b : ∀ i, D.Class i) (h : read D a ≠ read D b) :
    ∀ᶠ i in l, a i ≠ b i := by
  have hfar := D.far_of_correct_ne (fun i => D.minRepresentative (a i))
    (fun i => D.minRepresentative (b i)) h
  filter_upwards [D.eventually_equivalence, hfar] with i he hn
  intro hab
  apply hn
  apply (D.rel_iff_near i he _ _).mp
  apply Quotient.exact
  simpa only [D.minRepresentative_class] using hab

/-- Large-set exact transfer of the genuine varying four-relator
instances, from the corrected limiting code and representation of B.
There is no assumed uniform cutoff in the input machine instance;
each coordinate can carry a different tile set and different gates. -/
theorem eventually_periodic_of_limit (K : AddTransfer D) (U : Transfer D T)
    (hKill : ∀ j, U.limitOp (gateGerm l T (equationGate T j)) = 0)
    (hDetect : U.limitOp (gateGerm l T (witnessGate T)) ≠ 0) :
    ∀ᶠ i in l, Wang.HasDoublyPeriodicTiling (T i) := by
  let _ (i : I) : Nonempty (D.Class i) := ⟨K.zero i⟩
  have hkill (j : Fin 4) :
      ∀ᶠ i in l, ∀ x, U.op i (equations (T i) j).polynomial x = K.zero i := by
    apply eventually_all_of_sections
    intro x
    apply (eventually_eq_iff_read_eq D _ _).mpr
    change read D (fun i => U.op i (equationGate T j i).val (x i)) = read D K.zero
    rw [U.read_op _, hKill j, LinearMap.zero_apply, K.read_zero]
  have hk : ∀ᶠ i in l, ∀ (j : Fin 4) x, U.op i (equations (T i) j).polynomial x = K.zero i :=
    eventually_all.mpr hkill
  have hd : ∀ᶠ i in l, ∃ x, U.op i witness.polynomial x ≠ K.zero i := by
    have hc : ∃ c, U.limitOp (gateGerm l T (witnessGate T)) c ≠ 0 := by
      by_contra! h
      apply hDetect
      ext c
      exact h c
    obtain ⟨c, hc⟩ := hc
    obtain ⟨x, hx⟩ := read_surjective D c
    have hn : read D (fun i => U.op i (witnessGate T i).val (x i)) ≠ read D K.zero := by
      rw [U.read_op _, hx, K.read_zero]
      exact hc
    exact (eventually_ne_of_read_ne D _ _ hn).mono fun i hi => ⟨x i, hi⟩
  filter_upwards [K.eventually_binary_laws, U.eventually_zero_and_add K,
    U.eventually_ring_gates K, hk, hd] with i hGroup hLinear hL hk' hd'
  exact coordinate_periodic (T i) (K.add i) (K.zero i) hGroup (U.op i)
    hLinear hL.1 hL.2.1 hL.2.2.1 hL.2.2.2 hk' hd'

end Limit
end Papers.LowTotalDegree.BCSHalting.FiniteModuleExtraction
