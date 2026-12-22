module

public import Papers.LowTotalDegree.BCSHalting.FiniteGateTransfer
public import Papers.LowTotalDegree.BCSHalting.FourRelatorCompiler
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! Build exactly the finite gate-value lists used by the four-relator
compiler. Subtraction is compiled as addition in characteristic two.
The gate induction consumes only the operations actually evaluated. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteCircuitGates

open FourRelatorCompiler

/-- Normalize the concrete compiler's signed expressions to the binary
addition/multiplication gate alphabet. -/
def normalize {G : Type} : RelatorExpr G → RingExpr G
  | .one => .one
  | .var a => .gen a
  | .add a b => .add (normalize a) (normalize b)
  | .sub a b => .add (normalize a) (normalize b)
  | .mul a b => .mul (normalize a) (normalize b)

theorem eval_normalize {G : Type} {R : Type*} [Ring R] [CharP R 2] (v : G → R) (e : RelatorExpr G) :
    (normalize e).eval v = e.eval v := by
  induction e with
  | one => rfl
  | var a => rfl
  | add a b ha hb => simp only [normalize, RingExpr.eval, RelatorExpr.eval, ha, hb]
  | sub a b ha hb =>
    simp only [normalize, RingExpr.eval, RelatorExpr.eval, ha, hb, sub_eq_add_neg, CharTwo.neg_eq]
  | mul a b ha hb => simp only [normalize, RingExpr.eval, RelatorExpr.eval, ha, hb]

/-- The gate list contains each subexpression; duplicates are permitted
here and removed when producing the finite set of evaluated gate values. -/
def nodes {G : Type*} : RingExpr G → List (RingExpr G)
  | .zero => [.zero]
  | .one => [.one]
  | .gen a => [.gen a]
  | .add a b => .add a b :: (nodes a ++ nodes b)
  | .mul a b => .mul a b :: (nodes a ++ nodes b)

theorem mem_nodes_self {G : Type*} (e : RingExpr G) : e ∈ nodes e := by
  cases e <;> simp only [nodes, List.mem_cons, true_or]

/-- All the gates of the input compiler and distinguished output, including
the constants and the three input gates, irrespective of whether a
particular input actually uses every generator. -/
def circuits (T : Wang.TileSet) : List (RingExpr Generator) :=
  [.zero, .one, .gen .x, .gen .y, .gen .z] ++
    (List.ofFn (fun j : Fin 4 => normalize (equations T j))).flatMap nodes ++
    nodes (normalize witness)

theorem equation_nodes_mem (T : Wang.TileSet) (i : Fin 4) {e : RingExpr Generator}
    (h : e ∈ nodes (normalize (equations T i))) : e ∈ circuits T := by
  unfold circuits
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨normalize (equations T i), List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩))

theorem witness_nodes_mem (T : Wang.TileSet) {e : RingExpr Generator}
    (h : e ∈ nodes (normalize witness)) : e ∈ circuits T :=
  List.mem_append_right _ h

/-- Nested nodes are still in the same expanded circuit. -/
theorem nodes_closed {G : Type*} {e f g : RingExpr G}
    (hf : f ∈ nodes e) (hg : g ∈ nodes f) : g ∈ nodes e := by
  induction e with
  | zero =>
    have h : f = .zero := List.mem_singleton.mp hf
    exact h ▸ hg
  | one =>
    have h : f = .one := List.mem_singleton.mp hf
    exact h ▸ hg
  | gen a =>
    have h : f = .gen a := List.mem_singleton.mp hf
    exact h ▸ hg
  | add a b ha hb =>
    rcases List.mem_cons.mp hf with he | hf
    · exact he ▸ hg
    · exact List.mem_cons_of_mem _ ((List.mem_append.mp hf).elim
        (fun hf => List.mem_append_left _ (ha hf)) (fun hf => List.mem_append_right _ (hb hf)))
  | mul a b ha hb =>
    rcases List.mem_cons.mp hf with he | hf
    · exact he ▸ hg
    · exact List.mem_cons_of_mem _ ((List.mem_append.mp hf).elim
        (fun hf => List.mem_append_left _ (ha hf)) (fun hf => List.mem_append_right _ (hb hf)))

theorem circuits_closed (T : Wang.TileSet) {e g : RingExpr Generator}
    (he : e ∈ circuits T) (hg : g ∈ nodes e) : g ∈ circuits T := by
  unfold circuits at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        simp only [nodes, List.mem_singleton] at hg <;> subst g <;> simp [circuits]
    · obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
      exact equation_nodes_mem T j (nodes_closed he' hg)
  · exact witness_nodes_mem T (nodes_closed he hg)

/-- The carrier of the actual D-list consists of the values of the gates
in the binary free algebra. Its construction is separate from the
analytic production of a representation on these values. -/
noncomputable def gateValues (T : Wang.TileSet) : Finset (FreeAlgebra (ZMod 2) Generator) := by
  classical
  exact (circuits T).toFinset.image (RingExpr.eval (FreeAlgebra.ι (ZMod 2)))

theorem gateValue_mem (T : Wang.TileSet) {e : RingExpr Generator}
    (he : e ∈ circuits T) : e.eval (FreeAlgebra.ι (ZMod 2)) ∈ gateValues T := by
  classical
  exact Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, rfl⟩

/-- The single operation law tested at a gate node; its input gates and
output are actual evaluated values, not fresh formal labels. -/
def nodeLaw {G A B : Type*} [Zero A] [One A] [Add A] [Mul A]
    [Zero B] [One B] [Add B] [Mul B] (v : G → A) (φ : A → B) : RingExpr G → Prop
  | .zero => φ 0 = 0
  | .one => φ 1 = 1
  | .gen _ => True
  | .add a b => φ (a.eval v + b.eval v) = φ (a.eval v) + φ (b.eval v)
  | .mul a b => φ (a.eval v * b.eval v) = φ (a.eval v) * φ (b.eval v)

theorem respects_of_nodes {G A B : Type*} [Zero A] [One A] [Add A] [Mul A]
    [Zero B] [One B] [Add B] [Mul B] (v : G → A) (φ : A → B) (e : RingExpr G)
    (h : ∀ e' ∈ nodes e, nodeLaw v φ e') : RingExpr.RespectsGates v φ e := by
  induction e with
  | zero => exact h .zero (mem_nodes_self _)
  | one => exact h .one (mem_nodes_self _)
  | gen _ => trivial
  | add a b ha hb =>
    exact ⟨ha (fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_left _ hg))),
      hb (fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))),
      h (.add a b) (mem_nodes_self _)⟩
  | mul a b ha hb =>
    exact ⟨ha (fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_left _ hg))),
      hb (fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))),
      h (.mul a b) (mem_nodes_self _)⟩

/-- A map of the evaluated gate list need not be a global homomorphism:
the actual inputs sent through it evaluate the four relators and witness
correctly if the local gate laws hold. -/
theorem transfer_polynomials {R : Type*} [Ring R] [CharP R 2]
    (T : Wang.TileSet) (φ : FreeAlgebra (ZMod 2) Generator → R)
    (h : ∀ e ∈ circuits T, nodeLaw (FreeAlgebra.ι (ZMod 2)) φ e) :
    (∀ j, (equations T j).eval (fun a => φ (FreeAlgebra.ι (ZMod 2) a)) =
      φ (equations T j).polynomial) ∧
    witness.eval (fun a => φ (FreeAlgebra.ι (ZMod 2) a)) = φ witness.polynomial := by
  have he (e : RelatorExpr Generator)
      (he' : ∀ g ∈ nodes (normalize e), nodeLaw (FreeAlgebra.ι (ZMod 2)) φ g) :
      e.eval (fun a => φ (FreeAlgebra.ι (ZMod 2) a)) = φ e.polynomial := by
    let v := fun a => φ (FreeAlgebra.ι (ZMod 2) a)
    calc
      e.eval v = (normalize e).eval v := (eval_normalize v e).symm
      _ = φ ((normalize e).eval (FreeAlgebra.ι (ZMod 2))) :=
        RingExpr.eval_transfer (FreeAlgebra.ι (ZMod 2)) φ (normalize e)
          (respects_of_nodes _ φ _ he')
      _ = φ e.polynomial := congrArg φ (eval_normalize (FreeAlgebra.ι (ZMod 2)) e)
  exact ⟨fun j => he (equations T j) (fun g hg => h g (equation_nodes_mem T j hg)),
    he witness (fun g hg => h g (witness_nodes_mem T hg))⟩

end Papers.LowTotalDegree.BCSHalting.FiniteCircuitGates
