module

public import Papers.LowTotalDegree.ProjectionPCPNativeTicketPush
public import Papers.LowTotalDegree.ProjectionPCPFieldBitTicketDenominators
import Mathlib.Tactic

/-! The verified postprocessor writes the actual short-game rational
law when fed its exact positive hidden tickets in any order. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitTicketBridge

open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitGameCoins ProjectionPCPFieldBitExplicitGame
open ProjectionPCPFieldBitTicketDenominators ProjectionPCPExplicitProjection
open ProjectionPCPShortTables ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect
open ProjectionPCPNativeTicketPush Turing.MultiTapeTM

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "LiveDraw" => ActualDraw basis C read hs hRead sign
local notation "Alice" => AliceName basis C read hs hRead sign
local notation "Bob" => BobName basis C read hs hRead sign
local notation "Obs" => actualQuestions basis C read hs hRead sign

def liveDenominator (e : LiveDraw) : ℕ :=
  shortDenominator C basis read hs hRead sign e.val

set_option maxHeartbeats 550000 in
-- Unfold the dependent draw index only for the reciprocal mass identity.
theorem liveWeight_inverse (e : LiveDraw) :
    (liveDenominator basis C read hs hRead sign e : ℚ)⁻¹ =
      actualWeight basis C read hs hRead sign e :=
  (shortMass_inv C basis read hs hRead sign e.val).symm

set_option maxHeartbeats 650000 in
-- The actual input tracks the types of the dependent question names and slots.
def exactTickets (key : Alice × Bob ↪ Key) : Tickets :=
  reciprocalTickets Obs (liveDenominator basis C read hs hRead sign) key

set_option maxHeartbeats 650000 in
-- Instantiate the generic rational pushforward at the private dependent sampler.
theorem exactTable_of_perm (key : Alice × Bob ↪ Key) (ts : Tickets)
    (h : ts.Perm (exactTickets basis C read hs hRead sign key)) (x : Alice) (y : Bob) :
    tableWeight (table ts) (key (x, y)) = wireMass basis C read hs hRead sign x y := by
  have hp : ∀ e, 0 < liveDenominator basis C read hs hRead sign e :=
    shortDenominator_pos C basis read hs hRead sign
  have he := table_correct_of_perm Obs (liveDenominator basis C read hs hRead sign) key ts hp h x y
  have hw : (fun e => (liveDenominator basis C read hs hRead sign e : ℚ)⁻¹) =
      actualWeight basis C read hs hRead sign :=
    funext (liveWeight_inverse basis C read hs hRead sign)
  rw [hw] at he
  exact he

/-- Composition with a production ticket emitter is genuinely native. -/
theorem materialize_from_emitter {Input : Type} {enc : Input ↪ List Bool}
    {emit : Input → Tickets} (hp : ComputableInPolyTime emit enc ticketsEncoding) :
    ComputableInPolyTime (fun input => table (emit input)) enc
      (encPair encNat (encList ticketEncoding)) :=
  table_polytime.comp hp

end Papers.LowTotalDegree.ProjectionPCPFieldBitTicketBridge
