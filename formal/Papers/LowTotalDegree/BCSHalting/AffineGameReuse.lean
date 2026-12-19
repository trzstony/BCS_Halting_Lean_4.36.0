module

public import Papers.LowTotalDegree.BCSHalting.UpstreamGame
public import Mathlib.Data.ZMod.Basic
public import Papers.LowTotalDegree.BCSHalting.OutcomeRelabel

import Mathlib.Tactic

@[expose] public section
set_option linter.style.whitespace false
namespace Papers.LowTotalDegree.BCSHalting.AffineGameReuse

open QuantumParallelRepetition
abbrev Bit := ZMod 2

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The finite description used before the comparison-row encoding.
In the Lean game itself the strategy and value are upstream's definitions. -/
structure Data (X Y : Type) [Fintype X] [Fintype Y] (k : ℕ) where
  width : X → ℕ
  weight : X → Y → ℚ
  nonnegative : ∀ x y, 0 ≤ weight x y
  normalized : (∑ x, ∑ y, weight x y) = 1
  linear : ∀ x, Y → Matrix (Fin k) (Fin (width x)) Bit
  offset : X → Y → Fin k → Bit

def restrictBits {m b : ℕ} (h : m ≤ b) (a : Fin b → Bit) : Fin m → Bit :=
  fun i => a (Fin.castLE h i)

def padBits {m b : ℕ} (a : Fin m → Bit) : Fin b → Bit :=
  fun i => if hi : i.val < m then a ⟨i.val, hi⟩ else 0

theorem restrictBits_padBits {m b : ℕ} (h : m ≤ b) (a : Fin m → Bit) :
    restrictBits h (padBits (b := b) a) = a := by
  funext i
  simp [restrictBits, padBits, i.isLt]

def Data.signedAnswer {k : ℕ} (D : Data X Y k) (x : X) (y : Y)
    (a : Fin (D.width x) → Bit) : Fin k → Bit :=
  fun i => (∑ j, D.linear x y i j * a j) + D.offset x y i

/-- The direct upstream Game constructor. Extra coordinates in Alice's
uniform-width answer are ignored, rather than tested as extra constraints. -/
def asGame {k b : ℕ} (D : Data X Y k) (h : ∀ x, D.width x ≤ b) :
    Game X Y (Fin b → Bit) (Fin k → Bit) where
  questionWeight x y := D.weight x y
  weight_nonneg x y := by exact_mod_cast D.nonnegative x y
  weight_normalized := by exact_mod_cast D.normalized
  predicate x y a answer := decide (D.signedAnswer x y (restrictBits (h x) a) = answer)

theorem asGame_predicate {k b : ℕ} (D : Data X Y k) (h : ∀ x, D.width x ≤ b)
    (x : X) (y : Y) (a : Fin b → Bit) (answer : Fin k → Bit) :
    (asGame D h).predicate x y a answer = true ↔
      ∀ i, answer i = D.signedAnswer x y (restrictBits (h x) a) i := by
  simp only [asGame, decide_eq_true_eq]
  exact ⟨fun hh i => congrFun hh.symm i, fun hh => (funext hh).symm⟩

theorem asGame_predicate_pad {k b : ℕ} (D : Data X Y k) (h : ∀ x, D.width x ≤ b)
    (x : X) (y : Y) (a : Fin (D.width x) → Bit) (answer : Fin k → Bit) :
    (asGame D h).predicate x y (padBits a) answer = true ↔
      ∀ i, answer i = D.signedAnswer x y a i := by
  rw [asGame_predicate, restrictBits_padBits]

/-- Ignoring the spare coordinates does not change the value, irrespective
of which two widths large enough for every question are chosen. -/
theorem width_invariant {k b b' : ℕ} (D : Data X Y k)
    (h : ∀ x, D.width x ≤ b) (h' : ∀ x, D.width x ≤ b') :
    entangledValue (asGame D h) = entangledValue (asGame D h') := by
  refine OutcomeRelabel.same_value
    (fun x a => padBits (restrictBits (h x) a))
    (fun x a => padBits (restrictBits (h' x) a))
    rfl ?_ ?_
  · intro x y a z
    simp only [asGame, restrictBits_padBits]
  · intro x y a z
    simp only [asGame, restrictBits_padBits]

end Papers.LowTotalDegree.BCSHalting.AffineGameReuse
