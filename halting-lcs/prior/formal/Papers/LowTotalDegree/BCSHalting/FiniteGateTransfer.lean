module

public import Lean

/-! Gate semantics used after finite class extraction in main.tex §7.
A map between the extracted finite objects need only respect operations at the
gates which occur in the given expressions; no global approximate homomorphism
or uniform bound on input expression size is assumed by the circuit induction. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

universe u v w

/-- Unshared expression representation of the finite circuits (unfolded from a DAG). -/
inductive RingExpr (Gen : Type u) where
  | zero
  | one
  | gen (i : Gen)
  | add (a b : RingExpr Gen)
  | mul (a b : RingExpr Gen)

namespace RingExpr

variable {Gen : Type u} {A : Type v} {B : Type w}

def eval [Zero A] [One A] [Add A] [Mul A] (values : Gen → A) : RingExpr Gen → A
  | .zero => 0
  | .one => 1
  | .gen i => values i
  | .add a b => eval values a + eval values b
  | .mul a b => eval values a * eval values b

/-- The local hypotheses for one extracted gate list, recursively including its subexpressions. -/
def RespectsGates [Zero A] [One A] [Add A] [Mul A]
    [Zero B] [One B] [Add B] [Mul B] (values : Gen → A) (φ : A → B) :
    RingExpr Gen → Prop
  | .zero => φ 0 = 0
  | .one => φ 1 = 1
  | .gen _ => True
  | .add a b =>
    RespectsGates values φ a ∧ RespectsGates values φ b ∧
    φ (eval values a + eval values b) = φ (eval values a) + φ (eval values b)
  | .mul a b =>
    RespectsGates values φ a ∧ RespectsGates values φ b ∧
    φ (eval values a * eval values b) = φ (eval values a) * φ (eval values b)

theorem eval_transfer [Zero A] [One A] [Add A] [Mul A]
    [Zero B] [One B] [Add B] [Mul B]
    (values : Gen → A) (φ : A → B) (e : RingExpr Gen)
    (h : RespectsGates values φ e) :
    eval (fun i => φ (values i)) e = φ (eval values e) := by
  induction e with
  | zero => exact h.symm
  | one => exact h.symm
  | gen i => rfl
  | add a b ha hb =>
    change RespectsGates values φ a ∧ RespectsGates values φ b ∧ _ at h
    simp only [eval, ha h.1, hb h.2.1, h.2.2]
  | mul a b ha hb =>
    change RespectsGates values φ a ∧ RespectsGates values φ b ∧ _ at h
    simp only [eval, ha h.1, hb h.2.1, h.2.2]

/-- The characteristic-two expression for the distinguished element pzp, p=1+yx. -/
def cornerWord : RingExpr (Fin 3) :=
  let p := RingExpr.add RingExpr.one (RingExpr.mul (RingExpr.gen 1) (RingExpr.gen 0))
  RingExpr.mul (RingExpr.mul p (RingExpr.gen 2)) p

/-- The exact gate checks suffice to transfer the four vanishing output relations
and the one nonvanishing distinguished output. The construction of the finite
operator model satisfying these checks is not part of this lemma. -/
theorem transfer_four_and_corner [Zero A] [One A] [Add A] [Mul A]
    [Zero B] [One B] [Add B] [Mul B] (values : Fin 3 → A) (φ : A → B)
    (f : Fin 4 → RingExpr (Fin 3))
    (hf : ∀ i, RespectsGates values φ (f i))
    (hw : RespectsGates values φ cornerWord)
    (hfzero : ∀ i, φ (eval values (f i)) = 0)
    (hwnonzero : φ (eval values cornerWord) ≠ 0) :
    (∀ i, eval (fun j => φ (values j)) (f i) = 0) ∧
    eval (fun j => φ (values j)) cornerWord ≠ 0 := by
  refine ⟨fun i => (eval_transfer values φ (f i) (hf i)).trans (hfzero i), ?_⟩
  rw [eval_transfer values φ cornerWord hw]
  exact hwnonzero

end RingExpr
end Papers.LowTotalDegree.BCSHalting
