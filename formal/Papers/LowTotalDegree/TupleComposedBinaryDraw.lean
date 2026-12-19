module

public import Papers.LowTotalDegree.TupleChargedAnswerReduction
public import Papers.LowTotalDegree.TupleChargedLineSampler
import Mathlib.Tactic

/-! Executable composition of the actual question generator, circuit source
routine, field setup and acceptance check on one binary draw. The model here
charges binary coefficient operations and materialization, not tape moves. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open ConditionalProgram Finset

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => (Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s)
local notation "U" => BinaryWord (Fin k)
local notation "Q" => FiveQuestion (canonicalFiveLayout m s) U X Y Bits
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)
local notation "Reply" => FiveAnswer Bits h (4 * h)
local notation "Values" => (AnswerIndex h → Bits)

/-- The only source computations: the two original question routines and the
given succinct circuit routine. Charges are supplied by these routines. -/
structure BinaryDrawSource (m : Fin 5 → ℕ) (s k : ℕ) (X Y : Type) where
  left : BinaryWord (Fin k) → X × ℕ
  right : BinaryWord (Fin k) → Y × ℕ
  circuit : BinaryWord (Fin k) → CircuitCheck (Fin (wireCount m s)) s × ℕ

/-- Construct one question from the actual draw. Only a selected source
routine is run; the line branch computes a single normalization and uses
it for every coordinate. -/
def chargedBinaryQuestion (W : BinaryDrawSource m s k X Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (u : U) (z v : Pt) (t : Fin 8) : Q × ℕ :=
  letI := searchedExecutableBinaryField h s modulus hv
  if ht₀ : t = 0 then
    let r := chargedLineRepresentative (chargedFieldExpr modulus) E v z
    (.line u v r.1, r.2)
  else if ht : t.val ≤ 5 then
    let i : Fin 5 := ⟨t.val - 1, by
      have hn : t.val ≠ 0 := fun he => ht₀ (Fin.ext he)
      omega⟩
    let y := z ∘ (canonicalFiveLayout m s).address i
    if h₁ : i = 0 then
      let r := W.left u
      (.left r.1 (h₁ ▸ y), r.2)
    else if h₂ : i = 1 then
      let r := W.right u
      (.right r.1 (h₂ ▸ y), r.2)
    else (.auxiliary i u y, 0)
  else (.dummy t, 0)

theorem chargedBinaryQuestion_exact (W : BinaryDrawSource m s k X Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (u : U) (z v : Pt) (t : Fin 8) :
    letI := searchedExecutableBinaryField h s modulus hv
    (chargedBinaryQuestion W modulus hv u z v t).1 =
      fiveAliceQuestion (canonicalFiveLayout m s) (fun x => (W.left x).1)
        (fun x => (W.right x).1) u z v t := by
  let _ := searchedExecutableBinaryField h s modulus hv
  let _ := searchedBinaryCharacteristic h s modulus hv
  let _ := ZMod.algebra Bits 2
  by_cases ht : t = 0
  · simp only [chargedBinaryQuestion, fiveAliceQuestion, dite_eq_left ht]
    congr 1
    exact (chargedLineRepresentative_exact _ _ (searchedFieldExpr_exact h s modulus hv) v z).trans
      (conditionalRepresentative_apply v z)
  · simp only [chargedBinaryQuestion, fiveAliceQuestion, dite_eq_right ht]
    split
    · unfold predictionView
      split <;> try rfl
      split <;> rfl
    · rfl

theorem chargedBinaryQuestion_cost (W : BinaryDrawSource m s k X Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (u : U) (z v : Pt) (t : Fin 8) :
    (chargedBinaryQuestion W modulus hv u z v t).2 ≤
      (1 + 2 * h) * (33 * (25600 * (h + 1))^3) + 2 * h * E + (W.left u).2 + (W.right u).2 := by
  let _ := searchedExecutableBinaryField h s modulus hv
  have hs : s ≤ h := by unfold wireCount; omega
  unfold chargedBinaryQuestion
  split
  · exact ((chargedLineRepresentative_cost _ _ (chargedFieldExpr_cost modulus) v z).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (chosenFieldOpCharge_cubic hs)) _)).trans
      (by omega)
  · split
    · dsimp only
      split
      · simp only
        omega
      · split <;> simp only <;> omega
    · simp only
      omega

/-- This is one pass over the concrete random-register and reply storage,
including the questions' copied seed/vector portions and a framing allowance. -/
def binaryDrawCopyCharge (n e w : ℕ) : ℕ :=
  3 * w + (5 * n + 10 + 2 * answerWireSymbols n) * e + 24

/-- Extract the actual independently sampled registers and execute the
selected question routine, the circuit routine, and the arithmetic check.
The already-found modulus is shared by both phases. -/
def chargedBinaryDrawWith (W : BinaryDrawSource m s k X Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (w : Seed) (a : Reply) (b : Values) : (Q × (U × Pt) × Bool) × ℕ :=
  letI := searchedExecutableBinaryField h s modulus hv
  letI := searchedBinaryCharacteristic h s modulus hv
  letI := ZMod.algebra Bits 2
  let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hv) w
  let u := q.1
  let z := q.2.1
  let v := q.2.2.1
  let t := q.2.2.2
  let p := chargedBinaryQuestion W modulus hv u z v t
  let C := W.circuit u
  let r := searchedVerifierCoreCharged (fun _ : Unit => C.1) modulus hv () z v t a b
  ((p.1, (u,z), r.1), p.2 + C.2 + r.2 + binaryDrawCopyCharge h E k)

/-- Run the actual binary modulus search before the composed experiment. -/
def chargedBinaryDraw (W : BinaryDrawSource m s k X Y)
    (w : Seed) (a : Reply) (b : Values) : Option (Q × (U × Pt) × Bool) × ℕ :=
  match hr : (chargedSearchModulus E).1 with
  | none => (none, (chargedSearchModulus E).2)
  | some modulus =>
    let hv := (chargedSearchModulus_exact E).symm.trans hr
    let r := chargedBinaryDrawWith W modulus hv w a b
    (some r.1, (chargedSearchModulus E).2 + r.2)

theorem chargedBinaryDraw_eq_with (W : BinaryDrawSource m s k X Y)
    (modulus : Vector (ZMod 2) (E + 1)) (hv : searchBinaryModulus E = some modulus)
    (w : Seed) (a : Reply) (b : Values) :
    chargedBinaryDraw W w a b =
      (some (chargedBinaryDrawWith W modulus hv w a b).1,
        (chargedSearchModulus E).2 + (chargedBinaryDrawWith W modulus hv w a b).2) := by
  have hr := (chargedSearchModulus_exact E).trans hv
  unfold chargedBinaryDraw
  split
  · rename_i hn
    rw [hr] at hn
    contradiction
  · rename_i found hf
    cases Option.some.inj (hf.symm.trans hr)
    rfl

end Papers.LowTotalDegree.Tuple
