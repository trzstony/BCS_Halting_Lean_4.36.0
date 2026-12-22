module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeVisibleKeys
public import Papers.LowTotalDegree.ProjectionPCPProjectionTableGame
public import Papers.LowTotalDegree.ProjectionPCPFieldBitTicketBridge
import Mathlib.Tactic

/-! The exact ticket-permutation certificate identifies the actual table
with the short projection game, including the predicate read from its
supported rows. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeReadback

open QuantumParallelRepetition ProjectionPCPFieldSampler ProjectionPCPShortTables
open ProjectionPCPShortVerifier ProjectionPCPFieldBitExplicitGame
open ProjectionPCPFieldBitNativeFieldLabel ProjectionPCPFieldBitNativeVisibleKeys
open ProjectionPCPFieldBitTicketBridge ProjectionPCPNativeTicketTable
open ProjectionPCPNativeTicketCorrect ProjectionPCPNativeTicketPush ProjectionPCPExplicitProjection
open ProjectionPCPProjectionTableGame ProjectionPCPSupportGameIso ProjectionPCPShortXORInputs

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
  (e : F ≃ Fin q) (word : F ↪ List Bool)

local notation "X" => AliceName basis C read hs hRead sign
local notation "Y" => BobName basis C read hs hRead sign
local notation "XE" => aliceKey basis C read hs hRead sign e word
local notation "YE" => bobKey basis C read hs hRead sign e word
local notation "COL" => actualColumn basis C read hs hRead sign
local notation "JKEY" => jointlyEncoded basis C read hs hRead sign e word
local notation "OBS" => actualQuestions basis C read hs hRead sign

set_option maxHeartbeats 800000 in
-- All index and field instances are fixed before matching the dependent embeddings.
def canonicalTickets : Tickets :=
  @exactTickets F _ _ _ _ m ℓ q s k basis C read hs hRead sign JKEY

variable (ts : Tickets)
  (ht : ts.Perm (canonicalTickets basis C read hs hRead sign e word))

include ht in
theorem encoded_support (t : Ticket) (hm : t ∈ ts) : ∃ p : X × Y, t.1 = JKEY p := by
  have h := ht.mem_iff.mp hm
  change t ∈ (Finset.univ : Finset (ActualDraw basis C read hs hRead sign)).toList.map
    (reciprocalTicket OBS (liveDenominator basis C read hs hRead sign) JKEY) at h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  exact ⟨packed OBS a, rfl⟩

include ht in
theorem encoded_positive : ∀ t ∈ ts, 0 < t.2 := by
  intro t hm
  have hh : t ∈ canonicalTickets basis C read hs hRead sign e word := ht.mem_iff.mp hm
  have hp : ∀ a, 0 < liveDenominator basis C read hs hRead sign a :=
    ProjectionPCPFieldBitTicketDenominators.shortDenominator_pos C basis read hs hRead sign
  exact reciprocalTickets_positive OBS (liveDenominator basis C read hs hRead sign) JKEY hp t hh

variable (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)

local notation "G" => game basis C read hs hRead sign hk hm hℓ hq

include ht in
theorem encoded_mass (x : X) (y : Y) :
    (tableWeight (table ts) (JKEY (x, y)) : ℝ) = (G).questionWeight x y := by
  rw [game_questionWeight]
  exact_mod_cast @exactTable_of_perm F _ _ _ _ m ℓ q s k basis C read hs hRead sign JKEY ts ht x y

theorem encoded_predicate (x : X) (y : Y) (a : Fin 4) (b : Bit) :
    (G).predicate x y a b = decide (COL x y a = binaryBit b) := by
  change decide (projectedBit x.val y.val a = b) =
    decide (binaryBit (projectedBit x.val y.val a) = binaryBit b)
  simp only [binaryBit.injective.eq_iff]

include ht in
def readbackEquiv :
    SupportIso G
      (tableGame G XE YE binaryBit (table ts)
        (table_mass G XE YE COL ts (encoded_support basis C read hs hRead sign e word ts ht)
          (encoded_mass basis C read hs hRead sign e word ts ht hk hm hℓ hq))) :=
  tableSupportIso G XE YE binaryBit COL ts (encoded_support basis C read hs hRead sign e word ts ht)
    (encoded_mass basis C read hs hRead sign e word ts ht hk hm hℓ hq)
    (encoded_predicate basis C read hs hRead sign hk hm hℓ hq)

end Papers.LowTotalDegree.ProjectionPCPShortNativeReadback
