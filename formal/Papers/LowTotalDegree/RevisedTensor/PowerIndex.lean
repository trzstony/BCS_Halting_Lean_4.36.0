module

public import Papers.LowTotalDegree.RevisedTensor.TensorMeasurement
import Mathlib.Tactic

/-! Product indices with recursive tensor associativity and their coordinate views. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

universe u v w

def PowerIndex (A : Type u) : ℕ → Type u
  | 0 => ULift Unit
  | n + 1 => A × PowerIndex A n

instance powerIndexUniqueZero (A : Type u) : Unique (PowerIndex A 0) :=
  inferInstanceAs (Unique (ULift Unit))

instance powerIndexFintype (A : Type u) [Fintype A] (n : ℕ) : Fintype (PowerIndex A n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (ULift Unit))
  | succ n _ => exact inferInstanceAs (Fintype (A × PowerIndex A n))

instance powerIndexNonempty (A : Type u) [Nonempty A] (n : ℕ) : Nonempty (PowerIndex A n) := by
  induction n with
  | zero => exact inferInstanceAs (Nonempty (ULift Unit))
  | succ n _ => exact inferInstanceAs (Nonempty (A × PowerIndex A n))

instance powerIndexDecidableEq (A : Type u) [DecidableEq A] (n : ℕ) :
    DecidableEq (PowerIndex A n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq (ULift Unit))
  | succ n _ => exact inferInstanceAs (DecidableEq (A × PowerIndex A n))

def powerIndexEquiv (A : Type u) : (n : ℕ) → PowerIndex A n ≃ (Fin n → A)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ULift.up ()
      left_inv := by rintro ⟨⟨⟩⟩; rfl
      right_inv := by intro f; funext i; exact Fin.elim0 i }
  | n + 1 => (Equiv.prodCongr (Equiv.refl A) (powerIndexEquiv A n)).trans
      (Fin.consEquiv (fun _ : Fin (n + 1) => A))

def powerMap₂ {A : Type u} {B : Type v} {C : Type w} (f : A → B → C) :
    (n : ℕ) → PowerIndex A n → PowerIndex B n → PowerIndex C n
  | 0, _, _ => ULift.up ()
  | n + 1, (a, as), (b, bs) => (f a b, powerMap₂ f n as bs)

end Papers.LowTotalDegree.RevisedTensor
