module

public import Papers.LowTotalDegree.TupleVerifierArithmetic
import Mathlib.Tactic

/-! Executable field operations for the actual answer-reduction verifier.
No multivariate polynomial is constructed by the checker. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial Cslib.BitString

variable {F U : Type} [Field F] [DecidableEq F] {h d s : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)

/-- Enumerate the eight gate inputs explicitly as their binary labels. -/
def gateBits (i : Fin 8) (j : Fin 3) : Bool := i.val.testBit j.val

def gateBitNumber (w : Fin 3 → Bool) : Fin 8 :=
  ⟨(w 0).toNat + 2 * (w 1).toNat + 4 * (w 2).toNat, by
    cases h₀ : w 0 <;> cases h₁ : w 1 <;> cases h₂ : w 2 <;> simp⟩

/-- This enumeration uses no choice and is reused by every gate check. -/
def exactCube3 : Fin 8 ≃ (Fin 3 → Bool) where
  toFun := gateBits
  invFun := gateBitNumber
  left_inv := by decide
  right_inv := by decide

/-- Evaluate the gate factor in its factored eight-entry truth-table form. -/
def gateFieldValue (G : CircuitCheck (Fin h) s) (z : Pt) (j : Fin s) : F :=
  ∑ r, bitVal F (decide (gateBits r 2 = G.gate j (gateBits r 0) (gateBits r 1))) *
    ∏ k, if gateBits r k then z (G.wire j k) else 1 - z (G.wire j k)

omit [DecidableEq F] in
theorem gateFieldValue_exact (G : CircuitCheck (Fin h) s) (z : Pt) (j : Fin s) :
    gateFieldValue G z j = eval z (G.gatePoly j) := by
  simp only [gateFieldValue, CircuitCheck.gatePoly, eval_rename, eval_multilinearExtension_eq_sum,
    eval_indicatorPoly_apply]
  exact Fintype.sum_equiv exactCube3 _ _ (fun _ => rfl)

/-- The executable field identity check on Bob's full submitted wire tuple. -/
def identityWireCheck (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (a : Sym) : Bool :=
  decide (z G.output * (∏ j, gateFieldValue G z j) * (∏ i, (a (Sum.inl i) - z (L.literal i))) =
    ∑ j, a (Sum.inr j) * z j * (1 - z j))

@[simp] theorem identityWireCheck_exact (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (a : Sym) :
    identityWireCheck L G z a = true ↔ identityAt L G z a := by
  simp [identityWireCheck, identityAt, CircuitCheck.acceptPoly, gateFieldValue_exact]

/-- The actual line/prediction/dummy comparison uses only field arithmetic,
the already-visible tag and direction, and finite wire data. -/
def comparisonWireCheck (z v : Pt) (t : Fin 8) (a : FiveAnswer F h d) (b : Sym) : Bool :=
  if ht : t = 0 then
    match a with
    | .line c => if hv : v = 0 then true else
        decide (∀ i, (wireHorner (z (firstPivot v hv) / v (firstPivot v hv))
          (d + 1) (c i)).eval = b i)
    | _ => false
  else if hl : t.val ≤ 5 then
    let i : Fin 5 := ⟨t.val - 1, by
      have hn : t.val ≠ 0 := fun he => ht (Fin.ext he)
      omega⟩
    match a with
    | .predict x => decide (x = b (Sum.inl i))
    | _ => false
  else
    match a with
    | .dummy => true
    | _ => false

theorem comparisonWireCheck_exact (z v : Pt) (t : Fin 8) (a : FiveAnswer F h d) (b : Sym) :
    comparisonWireCheck z v t a b = true ↔ fiveComparison z v t a b := by
  by_cases ht : t = 0
  · by_cases hv : v = 0 <;> cases a <;>
      simp [comparisonWireCheck, fiveComparison, ht, hv, wireHorner_eval_actual]
  · by_cases hl : t.val ≤ 5 <;> cases a <;> simp [comparisonWireCheck, fiveComparison, ht, hl]

def fiveWireVerifier (L : FiveLayout (Fin h)) (G : U → CircuitCheck (Fin h) s)
    (u : U) (z v : Pt) (t : Fin 8) (a : FiveAnswer F h d) (b : Sym) : Bool :=
  identityWireCheck L (G u) z b && comparisonWireCheck z v t a b

theorem fiveWireVerifier_exact (L : FiveLayout (Fin h)) (G : U → CircuitCheck (Fin h) s)
    (u : U) (z v : Pt) (t : Fin 8) (a : FiveAnswer F h d) (b : Sym) :
    fiveWireVerifier L G u z v t a b = true ↔ fiveAccept L G u z v t a b := by
  simp [fiveWireVerifier, fiveAccept, comparisonWireCheck_exact]

end Papers.LowTotalDegree.Tuple
