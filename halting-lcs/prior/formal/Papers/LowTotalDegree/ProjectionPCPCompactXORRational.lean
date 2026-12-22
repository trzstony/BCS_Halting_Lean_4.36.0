module

public import Papers.LowTotalDegree.ProjectionPCPCompactXOR
public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORKernel
import Mathlib.Tactic

/-! Rationality of the exact signed normalized coefficient functional,
independently of a choice of common integer denominator. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactXORRational

open Finset QuantumParallelRepetition
open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORNormalize
open BCSHalting.ThreePlayerXORKernel ProjectionPCPCompactXOR
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

variable (G : Game X Y A B) (π : X → Y → A → B) (a₀ : A) (b₀ : B)
  (w : X → Y → ℚ) (r : ℚ)

def rationalRaw (q : Displayed (X × Y) a₀ b₀) : ℚ :=
  w q.1.1 q.1.2 * rationalConditionalMass (π q.1.1 q.1.2) a₀ b₀ r ((), q.2)

def rationalCoefficient (q : Displayed (X × Y) a₀ b₀) : ℚ :=
  rationalRaw π a₀ b₀ w r q / ∑ j, |rationalRaw π a₀ b₀ w r j|

theorem rationalRaw_cast (hw : ∀ x y, G.questionWeight x y = (w x y : ℝ))
    (q : Displayed (X × Y) a₀ b₀) :
    (rationalRaw π a₀ b₀ w r q : ℝ) =
      signedMass (displayed (fun e : X × Y => π e.1 e.2) a₀ b₀)
        (originalWeight (fun e : X × Y => G.questionWeight e.1 e.2) r)
        (discardedSign (fun e : X × Y => π e.1 e.2) a₀ b₀) q := by
  rcases q with ⟨⟨x, y⟩, f, g, h⟩
  rw [signedMass_edge_factor]
  simp only [rationalRaw, Rat.cast_mul, rationalConditionalMass_exact, hw]

theorem rationalCoefficient_cast (hw : ∀ x y, G.questionWeight x y = (w x y : ℝ))
    (q : Displayed (X × Y) a₀ b₀) :
    (rationalCoefficient π a₀ b₀ w r q : ℝ) = coefficient G π a₀ b₀ r q := by
  rw [coefficient, foldedWeight_mul_sign]
  simp only [rationalCoefficient, Rat.cast_div, Rat.cast_sum, Rat.cast_abs,
    rationalRaw_cast G π a₀ b₀ w r hw, totalAbs]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem repeat_rational (hw : ∀ x y, G.questionWeight x y = (w x y : ℝ))
    (t : ℕ) (xs : Fin t → X) (ys : Fin t → Y) :
    (G.repeat t).questionWeight xs ys = ((∏ i, w (xs i) (ys i) : ℚ) : ℝ) := by
  simp only [Game.repeat_questionWeight, hw, Rat.cast_prod]

section Actual

open Cslib.Logic.PL ProjectionPCPCompactGame ProjectionPCPCompactGraph

variable (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3) (t : ℕ)

local notation "X'" => (Fin t → AliceTicket φ hφ h₃)
local notation "Y'" => (Fin t → BobTicket φ hφ h₃)
local notation "A'" => (Fin t → Fin 4)
local notation "B'" => (Fin t → ProjectionPCPShortTables.Bit)

def repeatedWeight (xs : X') (ys : Y') : ℚ :=
  ∏ i, wireRational φ hφ h₃ (xs i) (ys i)

open Classical in
theorem actual_rationality (r : ℚ) (q : Displayed (X' × Y') (0 : A') (0 : B')) :
    (rationalCoefficient (repeatProject φ hφ h₃ t) 0 0 (repeatedWeight φ hφ h₃ t) r q : ℝ) =
      coefficient ((wireGame φ hφ h₃).repeat t) (repeatProject φ hφ h₃ t) 0 0 r q :=
  rationalCoefficient_cast _ _ 0 0 (repeatedWeight φ hφ h₃ t) r
    (repeat_rational (wireGame φ hφ h₃) (wireRational φ hφ h₃) (wireRational_cast φ hφ h₃) t)
    q

end Actual

end Papers.LowTotalDegree.ProjectionPCPCompactXORRational
