module

public import Papers.LowTotalDegree.TupleComposedBinaryDraw
import Mathlib.Tactic

/-! A polynomial source-budget theorem for the whole composed binary draw,
including field setup and both source and verifier computation. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open ConditionalProgram Polynomial

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)
local notation "Reply" => FiveAnswer Bits h (4 * h)
local notation "Values" => (AnswerIndex h → Bits)

/-- Charge setup, question generation, the source circuit call, the core,
and random-register / fixed-width answer copies, respectively. It is written
over a semiring so the same expression is a computable polynomial. -/
def binaryCompositeBudget {R : Type} [Semiring R] (n e k σ c : R) : R :=
  23 * (25600 * (n + 1))^5 +
  ((1 + 2 * n) * (33 * (25600 * (n + 1))^3) + 2 * n * e) + c +
  (109 * (n + 1)^2 * (33 * (25600 * (n + 1))^3) +
    (3 * n + 6) * (25600 * (n + 1)) + 8 * σ) +
  (3 * k + (5 * n + 10 + 2 * ((n + 5) * (4 * n + 1))) * e + 24)

/-- Single uniform polynomial for the entire draw, given an upper bound
on the original seed width, circuit/layout widths, and source callback cost.
The field exponent is charged by the proved linear upper bound in the layout. -/
noncomputable def binaryCompositePolynomial : Polynomial ℕ :=
  binaryCompositeBudget Polynomial.X (25600 * (Polynomial.X + 1)) Polynomial.X Polynomial.X
    (3 * Polynomial.X)

theorem eval_binaryCompositePolynomial (n : ℕ) :
    binaryCompositePolynomial.eval n = binaryCompositeBudget n (25600 * (n + 1)) n n (3 * n) := by
  simp [binaryCompositePolynomial, binaryCompositeBudget]

/-- The actual combined check, not just the field-expression core, has a
polynomial bit charge under the three stated bounds on the source routines. -/
theorem chargedBinaryDraw_cost (W : BinaryDrawSource m s k X Y)
    (N : ℕ) (hk : k ≤ N) (hn : h ≤ N)
    (hc₁ : ∀ u, (W.left u).2 ≤ N) (hc₂ : ∀ u, (W.right u).2 ≤ N)
    (hc₃ : ∀ u, (W.circuit u).2 ≤ N)
    (w : Seed) (a : Reply) (b : Values) :
    (chargedBinaryDraw W w a b).2 ≤ binaryCompositePolynomial.eval N := by
  obtain ⟨modulus, hv⟩ := searchBinaryModulus_complete h s
  have hs : s ≤ h := by unfold wireCount; omega
  let _ := searchedExecutableBinaryField h s modulus hv
  let _ := searchedBinaryCharacteristic h s modulus hv
  let _ := ZMod.algebra Bits 2
  let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hv) w
  let G := fun _ : Unit => (W.circuit q.1).1
  have hq := chargedBinaryQuestion_cost W modulus hv q.1 q.2.1 q.2.2.1 q.2.2.2
  have hp := searchedVerifierCoreCharged_cost G modulus hv () q.2.1 q.2.2.1 q.2.2.2 a b
  have hg := hc₃ q.1
  have h₁ := hc₁ q.1
  have h₂ := hc₂ q.1
  rw [chargedBinaryDraw_eq_with W modulus hv]
  change (chargedSearchModulus E).2 +
    ((chargedBinaryQuestion W modulus hv q.1 q.2.1 q.2.2.1 q.2.2.2).2 +
      (W.circuit q.1).2 +
      (searchedVerifierCoreCharged G modulus hv () q.2.1 q.2.2.1 q.2.2.2 a b).2 +
      binaryDrawCopyCharge h E k) ≤ _
  have hsetup := chosenSearchModulusCharge hs
  have htotal : (chargedSearchModulus E).2 +
      ((chargedBinaryQuestion W modulus hv q.1 q.2.1 q.2.2.1 q.2.2.2).2 +
        (W.circuit q.1).2 +
        (searchedVerifierCoreCharged G modulus hv () q.2.1 q.2.2.1 q.2.2.2 a b).2 +
        binaryDrawCopyCharge h E k) ≤ binaryCompositeBudget h E k s (3 * N) := by
    unfold binaryCompositeBudget binaryDrawCopyCharge answerWireSymbols at *
    omega
  apply htotal.trans
  rw [eval_binaryCompositePolynomial]
  have he : E ≤ 25600 * (N + 1) :=
    ((Nat.lt_two_pow_self (n := E)).le.trans (fieldPower_linear hs).le).trans
      (Nat.mul_le_mul_left 25600 (Nat.add_le_add_right hn _))
  have hsN : s ≤ N := hs.trans hn
  unfold binaryCompositeBudget
  gcongr

/-- Substitute any polynomial source-time and source-size envelope. This is
the bound in the manuscript's external size parameter `B`, at the binary
coefficient-operation level, including the original source callbacks. -/
theorem chargedBinaryDraw_poly_in_source_size (W : BinaryDrawSource m s k X Y)
    (p : Polynomial ℕ) (B : ℕ) (hk : k ≤ p.eval B) (hh : h ≤ p.eval B)
    (hc₁ : ∀ u, (W.left u).2 ≤ p.eval B) (hc₂ : ∀ u, (W.right u).2 ≤ p.eval B)
    (hc₃ : ∀ u, (W.circuit u).2 ≤ p.eval B) (w : Seed) (a : Reply) (b : Values) :
    (chargedBinaryDraw W w a b).2 ≤ (binaryCompositePolynomial.comp p).eval B := by
  rw [eval_comp]
  exact chargedBinaryDraw_cost W (p.eval B) hk hh hc₁ hc₂ hc₃ w a b

end Papers.LowTotalDegree.Tuple
