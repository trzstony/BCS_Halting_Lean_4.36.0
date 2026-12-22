module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitGame
import Mathlib.Tactic

/-! Every sampled short-game ticket has reciprocal integral weight.
Zero denotes an excluded private ticket; this avoids a rational division
input to the native final table pass. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitTicketDenominators

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitDrawMass ProjectionPCPFieldBitCoinMass
open ProjectionPCPFieldBitGameCoins ProjectionPCPFieldBitExplicitGame
open ProjectionPCPShortTables ProjectionPCPShortOccurrence
open BCSHalting RecoveryPuncturedDesign

theorem inv_cast_nat_mul (x y : ℕ) : ((x * y : ℕ) : ℚ)⁻¹ = (x : ℚ)⁻¹ * (y : ℚ)⁻¹ := by
  rw [Nat.cast_mul, mul_inv_rev, mul_comm]

def uniformDenominator {A : Type} [DecidableEq A] (u : Finset A) (a : A) : ℕ :=
  if a ∈ u then u.card else 0

theorem uniformMass_inv {A : Type} [DecidableEq A] (u : Finset A) (a : A) :
    uniformMass u a = (uniformDenominator u a : ℚ)⁻¹ := by
  unfold uniformMass uniformDenominator
  split <;> simp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}

def jobDenominator : Job F m ℓ → ℕ
  | .inl _ => 2 * Fintype.card (LocalVerifierSampler.Line F m)
  | .inr _ => 2 * ℓ * Fintype.card (Fin m → F)

theorem jobMass_inv (j : Job F m ℓ) : jobMass j = (jobDenominator j : ℚ)⁻¹ := by
  cases j <;> simp only [jobMass, jobDenominator, inv_cast_nat_mul, div_eq_mul_inv, one_mul,
    Nat.cast_ofNat]

variable (C : Config F m ℓ q)

def drawDenominator : Draw F m ℓ s → ℕ
  | .line j l t => 3 * jobDenominator j * uniformDenominator univ l * uniformDenominator univ t
  | .inner j t w u => 3 * jobDenominator j * uniformDenominator (outerParameters C j) t *
      uniformDenominator univ w * uniformDenominator (innerAllowed C j) u
  | .outer j t w => 3 * jobDenominator j * uniformDenominator (outerParameters C j) t *
      uniformDenominator univ w

theorem drawMass_inv (r : Draw F m ℓ s) : drawMass C r = (drawDenominator C r : ℚ)⁻¹ := by
  cases r <;> simp only [drawMass, drawDenominator, jobMass_inv, uniformMass_inv,
    inv_cast_nat_mul, div_eq_mul_inv, one_mul, Nat.cast_ofNat]

variable {k : ℕ} [Algebra Bit F] (basis : F ≃ₗ[Bit] (Fin k → Bit))
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

def coinDenominator (e : Coin C s k) : ℕ :=
  drawDenominator C e.1 * Fintype.card (Point (Width k (right C e.1)) Bit) * 4

omit [Algebra Bit F] in
theorem coinMass_inv (e : Coin C s k) : coinMass C e = (coinDenominator C e : ℚ)⁻¹ := by
  simp only [coinMass, coinDenominator, drawMass_inv, inv_cast_nat_mul, div_eq_mul_inv,
    Nat.cast_ofNat]

def occurrenceDenominator (a : OccurrenceCoin basis C read hs hRead sign) : ℕ :=
  coinDenominator C a.1 * (coinRow basis C read hs hRead sign a.1).kind.arity

theorem occurrenceMass_inv (a : OccurrenceCoin basis C read hs hRead sign) :
    occurrenceMass basis C read hs hRead sign a =
      (occurrenceDenominator C basis read hs hRead sign a : ℚ)⁻¹ := by
  simp only [occurrenceMass, occurrenceDenominator, coinMass_inv, div_eq_mul_inv, inv_cast_nat_mul]

def shortDenominator : ShortCoin basis C read hs hRead sign → ℕ
  | .inl a => drawDenominator C a.1 * 3 * 2 *
      Fintype.card (OrderedPair (Width k (endpoint C a.1 a.2.1)) Bit) * 3
  | .inr (.inl a) => occurrenceDenominator C basis read hs hRead sign a.1 * 3 *
      Fintype.card (Partner (observedOccurrence basis C read hs hRead sign a.1).2) * 3
  | .inr (.inr a) => occurrenceDenominator C basis read hs hRead sign a * 3

theorem shortMass_inv (a : ShortCoin basis C read hs hRead sign) :
    shortMass basis C read hs hRead sign a =
      (shortDenominator C basis read hs hRead sign a : ℚ)⁻¹ := by
  rcases a with a | a | a <;>
    simp only [shortMass, shortDenominator, drawMass_inv, occurrenceMass_inv,
      inv_cast_nat_mul, div_eq_mul_inv, Nat.cast_ofNat]

theorem shortDenominator_pos (e : ActualDraw basis C read hs hRead sign) :
    0 < shortDenominator C basis read hs hRead sign e.val := by
  have hp := (Finset.mem_filter.mp e.property).2
  have he := shortMass_inv C basis read hs hRead sign e.val
  rw [he] at hp
  exact_mod_cast (inv_pos.mp hp)

end Papers.LowTotalDegree.ProjectionPCPFieldBitTicketDenominators
