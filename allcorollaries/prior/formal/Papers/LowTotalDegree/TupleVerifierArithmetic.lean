module

public import Papers.LowTotalDegree.TupleAnswerVerifier
import Mathlib.Tactic

/-! A small straight-line cost model for the actual verifier checks. The
identity is evaluated in factored form, without expanding its polynomial.
Each field operation is counted once; no binary field algorithm is assumed. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial Cslib.BitString

variable {F I : Type} [Field F] {s d h : ℕ}

/-- Arithmetic expression with field inputs and the three needed operations. -/
inductive FieldCheckExpr (F : Type) where
  | input (value : F)
  | add (a b : FieldCheckExpr F)
  | sub (a b : FieldCheckExpr F)
  | mul (a b : FieldCheckExpr F)
  | div (a b : FieldCheckExpr F)

def FieldCheckExpr.eval : FieldCheckExpr F → F
  | .input f => f
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .div a b => a.eval / b.eval

def FieldCheckExpr.cost : FieldCheckExpr F → ℕ
  | .input _ => 0
  | .add a b | .sub a b | .mul a b | .div a b => a.cost + b.cost + 1

/-- A single pass through a fixed finite vector of terms. -/
def FieldCheckExpr.addFin : (n : ℕ) → (Fin n → FieldCheckExpr F) → FieldCheckExpr F
  | 0, _ => .input 0
  | n + 1, f => .add (f 0) (addFin n (fun i => f i.succ))

def FieldCheckExpr.mulFin : (n : ℕ) → (Fin n → FieldCheckExpr F) → FieldCheckExpr F
  | 0, _ => .input 1
  | n + 1, f => .mul (f 0) (mulFin n (fun i => f i.succ))

@[simp] theorem FieldCheckExpr.eval_addFin (n : ℕ) (f : Fin n → FieldCheckExpr F) :
    (addFin n f).eval = ∑ j, (f j).eval := by
  induction n with
  | zero => simp [addFin, eval]
  | succ n ih => simp [addFin, eval, ih, Fin.sum_univ_succ]

@[simp] theorem FieldCheckExpr.eval_mulFin (n : ℕ) (f : Fin n → FieldCheckExpr F) :
    (mulFin n f).eval = ∏ j, (f j).eval := by
  induction n with
  | zero => simp [mulFin, eval]
  | succ n ih => simp [mulFin, eval, ih, Fin.prod_univ_succ]

theorem FieldCheckExpr.cost_addFin (n : ℕ) (f : Fin n → FieldCheckExpr F)
    (c : ℕ) (hc : ∀ j, (f j).cost ≤ c) : (addFin n f).cost ≤ n * (c + 1) := by
  induction n with
  | zero => simp [addFin, cost]
  | succ n ih =>
    have h₀ := hc 0
    have h := ih (fun i => f i.succ) (fun i => hc i.succ)
    simp only [addFin, cost, Nat.succ_mul]
    omega

theorem FieldCheckExpr.cost_mulFin (n : ℕ) (f : Fin n → FieldCheckExpr F)
    (c : ℕ) (hc : ∀ j, (f j).cost ≤ c) : (mulFin n f).cost ≤ n * (c + 1) := by
  induction n with
  | zero => simp [mulFin, cost]
  | succ n ih =>
    have h₀ := hc 0
    have h := ih (fun i => f i.succ) (fun i => hc i.succ)
    simp only [mulFin, cost, Nat.succ_mul]
    omega

noncomputable def cube3Equiv : (Fin 3 → Bool) ≃ Fin 8 :=
  (Fintype.equivFin _).trans (finCongr (by decide))

/-- Each gate factor uses precisely the constant-size three-bit table. -/
noncomputable def gateFieldExpr (G : CircuitCheck I s) (z : I → F) (j : Fin s) :
    FieldCheckExpr F :=
  .addFin 8 fun r =>
    let x := cube3Equiv.symm r
    .mul (.input (bitVal F (decide (x 2 = G.gate j (x 0) (x 1)))))
      (.mulFin 3 fun k => if x k then .input (z (G.wire j k))
        else .sub (.input 1) (.input (z (G.wire j k))))

theorem gateFieldExpr_eval (G : CircuitCheck I s) (z : I → F) (j : Fin s) :
    (gateFieldExpr G z j).eval = eval z (G.gatePoly j) := by
  simp only [gateFieldExpr, FieldCheckExpr.eval_addFin, FieldCheckExpr.eval,
    FieldCheckExpr.eval_mulFin, CircuitCheck.gatePoly, eval_rename,
    eval_multilinearExtension_eq_sum, eval_indicatorPoly_apply]
  refine Fintype.sum_equiv cube3Equiv.symm _ _ (fun r => ?_)
  congr 1
  refine prod_congr rfl fun k _ => ?_
  split <;> rfl

theorem gateFieldExpr_cost (G : CircuitCheck I s) (z : I → F) (j : Fin s) :
    (gateFieldExpr G z j).cost ≤ 64 := by
  unfold gateFieldExpr
  apply FieldCheckExpr.cost_addFin 8 _ 7
  intro r
  have h := FieldCheckExpr.cost_mulFin (F := F) 3
    (fun k => if cube3Equiv.symm r k then .input (z (G.wire j k))
      else .sub (.input 1) (.input (z (G.wire j k)))) 1
    (fun k => by split <;> simp [FieldCheckExpr.cost])
  simp only [FieldCheckExpr.cost]
  omega

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)

noncomputable def identityLeftExpr (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (a : Sym) : FieldCheckExpr F :=
  .mul (.mul (.input (z G.output)) (.mulFin s (gateFieldExpr G z)))
    (.mulFin 5 (fun i => .sub (.input (a (Sum.inl i))) (.input (z (L.literal i)))))

def identityRightExpr (z : Pt) (a : Sym) : FieldCheckExpr F :=
  .addFin h (fun j => .mul (.mul (.input (a (Sum.inr j))) (.input (z j)))
    (.sub (.input 1) (.input (z j))))

theorem identityExpr_checks_actual (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (a : Sym) :
    (identityLeftExpr L G z a).eval = (identityRightExpr z a).eval ↔ identityAt L G z a := by
  simp only [identityLeftExpr, identityRightExpr, identityAt, FieldCheckExpr.eval,
    FieldCheckExpr.eval_addFin, FieldCheckExpr.eval_mulFin, gateFieldExpr_eval,
    CircuitCheck.acceptPoly, map_mul, map_prod, eval_X]

theorem identityExpr_cost (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (a : Sym) :
    (identityLeftExpr L G z a).cost + (identityRightExpr z a).cost ≤ 65 * s + 4 * h + 12 := by
  have h₁ := FieldCheckExpr.cost_mulFin s (gateFieldExpr G z) 64 (gateFieldExpr_cost G z)
  have h₂ := FieldCheckExpr.cost_mulFin (F := F) 5
    (fun i => .sub (.input (a (Sum.inl i))) (.input (z (L.literal i)))) 1 (fun _ => rfl.le)
  have h₃ := FieldCheckExpr.cost_addFin (F := F) h
    (fun j => .mul (.mul (.input (a (Sum.inr j))) (.input (z j)))
      (.sub (.input 1) (.input (z j)))) 3 (fun _ => rfl.le)
  simp only [identityLeftExpr, identityRightExpr, FieldCheckExpr.cost]
  omega

/-- Horner evaluation, including leading zero wire coefficients. -/
def wireHorner (x : F) : (n : ℕ) → (Fin n → F) → FieldCheckExpr F
  | 0, _ => .input 0
  | n + 1, c => .add (.input (c 0)) (.mul (.input x) (wireHorner x n (fun i => c i.succ)))

theorem wireHorner_cost (x : F) (n : ℕ) (c : Fin n → F) : (wireHorner x n c).cost = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wireHorner, FieldCheckExpr.cost, ih]
    omega

theorem wireHorner_eval (x : F) (n : ℕ) (c : Fin n → F) :
    (wireHorner x n c).eval = ∑ j, c j * x ^ (j : ℕ) := by
  induction n with
  | zero => simp [wireHorner, FieldCheckExpr.eval]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [wireHorner, FieldCheckExpr.eval, ih, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, pow_succ', Finset.mul_sum]
    refine congrArg (c 0 + ·) (sum_congr rfl fun j _ => ?_)
    ring

theorem wireHorner_eval_actual (x : F) (c : Fin (d + 1) → F) :
    (wireHorner x (d + 1) c).eval = (polynomialFromWire c).eval x := by
  simp [wireHorner_eval, polynomialFromWire, Polynomial.eval_finsetSum]

end Papers.LowTotalDegree.Tuple
