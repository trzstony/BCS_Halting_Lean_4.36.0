module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! Truth tables of the two-bit Alice answers in the short projection verifier. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPShortTables

abbrev Bit := ZMod 2

def parityEquality (a : Fin 4) : Fin 2 → Bit :=
  fun _ => if a.val % 2 = 0 then 0 else 1

def evenTriple (a : Fin 4) : Fin 3 → Bit :=
  let x : Bit := if a.val % 2 = 0 then 0 else 1
  let y : Bit := if a.val / 2 = 0 then 0 else 1
  ![x, y, x + y]

/-- The offsets record the affine rather than linear false-literal indicators. -/
def andEquation (offset₁ offset₂ : Bit) (a : Fin 4) : Fin 3 → Bit :=
  let v := evenTriple a
  ![v 0, v 1, (v 0 + offset₁) * (v 1 + offset₂)]

/-- Three legal assignments, with one repeated to give four answer names. -/
def zeroProduct (offset : Bit) (a : Fin 4) : Fin 2 → Bit :=
  ![if a = 2 then 1 else 0, (if a = 1 then 1 else 0) + offset]

theorem parityEquality_legal (a : Fin 4) : parityEquality a 0 = parityEquality a 1 := rfl

theorem parityEquality_complete :
    ∀ x : Fin 2 → Bit, x 0 = x 1 → ∃ a : Fin 4, parityEquality a = x := by
  decide +kernel

theorem evenTriple_legal (a : Fin 4) : evenTriple a 2 = evenTriple a 0 + evenTriple a 1 := by
  fin_cases a <;> decide +kernel

theorem evenTriple_complete :
    ∀ x : Fin 3 → Bit, x 2 = x 0 + x 1 → ∃ a : Fin 4, evenTriple a = x := by
  decide +kernel

theorem andEquation_legal (offset₁ offset₂ : Bit) (a : Fin 4) :
    andEquation offset₁ offset₂ a 2 =
      (andEquation offset₁ offset₂ a 0 + offset₁) * (andEquation offset₁ offset₂ a 1 + offset₂) :=
  rfl

theorem andEquation_complete :
    ∀ (offset₁ offset₂ : Bit) (x : Fin 3 → Bit),
      x 2 = (x 0 + offset₁) * (x 1 + offset₂) → ∃ a : Fin 4, andEquation offset₁ offset₂ a = x := by
  decide +kernel

theorem zeroProduct_legal (offset : Bit) (a : Fin 4) :
    zeroProduct offset a 0 * (zeroProduct offset a 1 + offset) = 0 := by
  fin_cases offset <;> fin_cases a <;> decide +kernel

theorem zeroProduct_complete :
    ∀ (offset : Bit) (x : Fin 2 → Bit), x 0 * (x 1 + offset) = 0 →
      ∃ a : Fin 4, zeroProduct offset a = x := by
  decide +kernel

theorem clause_equations :
    ∀ f₁ f₂ f₃ : Bit, (f₁ = 0 ∨ f₂ = 0 ∨ f₃ = 0) ↔
      ∃ w : Bit, w = f₁ * f₂ ∧ w * f₃ = 0 := by
  decide +kernel

end Papers.LowTotalDegree.ProjectionPCPShortTables
