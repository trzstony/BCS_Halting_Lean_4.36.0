module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeReadback
public import Papers.LowTotalDegree.ProjectionPCPDecodedWire
import Mathlib.Tactic

/-! Exact table readback on alphabets determined by the wire itself. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPActualDecodedWire

open Finset QuantumParallelRepetition ProjectionPCPFieldSampler ProjectionPCPShortTables
open ProjectionPCPFieldBitExplicitGame ProjectionPCPFieldBitTicketBridge
open ProjectionPCPFieldBitNativeVisibleKeys ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPShortNativeReadback ProjectionPCPDecodedWire ProjectionPCPSupportGameIso
open ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketPush ProjectionPCPExplicitProjection

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
  (e : F ≃ Fin q) (word : F ↪ List Bool) (ts : Tickets)
  (ht : ts.Perm (canonicalTickets basis C read hs hRead sign e word))

local notation "X" => AliceName basis C read hs hRead sign
local notation "Y" => BobName basis C read hs hRead sign
local notation "XE" => aliceKey basis C read hs hRead sign e word
local notation "YE" => bobKey basis C read hs hRead sign e word
local notation "COL" => actualColumn basis C read hs hRead sign
local notation "JKEY" => jointlyEncoded basis C read hs hRead sign e word
local notation "OBS" => actualQuestions basis C read hs hRead sign
local notation "D" => ActualDraw basis C read hs hRead sign

include ht in
theorem packedKey_mem (a : D) : JKEY (packed OBS a) ∈ ts.map Prod.fst := by
  apply List.mem_map.mpr
  refine ⟨reciprocalTicket OBS (liveDenominator basis C read hs hRead sign) JKEY a, ?_, rfl⟩
  apply ht.mem_iff.mpr
  change _ ∈ (univ : Finset D).toList.map
    (reciprocalTicket OBS (liveDenominator basis C read hs hRead sign) JKEY)
  exact List.mem_map.mpr ⟨a, by simp, rfl⟩

include ht in
theorem leftCoverage (x : X) : ∃ y : Y, JKEY (x, y) ∈ ts.map Prod.fst := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.property
  have hx : (packed OBS a).1 = x := Subtype.ext ha
  exact ⟨(packed OBS a).2, hx ▸ packedKey_mem basis C read hs hRead sign e word ts ht a⟩

include ht in
theorem rightCoverage (y : Y) : ∃ x : X, JKEY (x, y) ∈ ts.map Prod.fst := by
  classical
  obtain ⟨a, _, ha⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp y.property
  have hy : (packed OBS a).2 = y := Subtype.ext ha
  exact ⟨(packed OBS a).1, hy ▸ packedKey_mem basis C read hs hRead sign e word ts ht a⟩

variable (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)
local notation "G" => game basis C read hs hRead sign hk hm hℓ hq
local notation "SUP" => encoded_support basis C read hs hRead sign e word ts ht
local notation "CLEFT" => leftCoverage basis C read hs hRead sign e word ts ht
local notation "CRIGHT" => rightCoverage basis C read hs hRead sign e word ts ht
local notation "MASS" => encoded_mass basis C read hs hRead sign e word ts ht hk hm hℓ hq

include ht hk hm hℓ hq in
theorem wireValid : Valid (table ts) := valid_of_exact G XE YE COL ts SUP CLEFT CRIGHT MASS

include ht in
def wireIso : SupportIso G
    (ProjectionPCPDecodedWire.asGame binaryBit (table ts)
      (wireValid basis C read hs hRead sign e word ts ht hk hm hℓ hq)) :=
  decodedIso G XE YE COL ts SUP CLEFT CRIGHT MASS binaryBit
    (encoded_predicate basis C read hs hRead sign hk hm hℓ hq)

end Papers.LowTotalDegree.ProjectionPCPActualDecodedWire
