module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeVisibleValidity
public import Papers.LowTotalDegree.ProjectionPCPShortNativeVisibleCodec
public import Papers.LowTotalDegree.ProjectionPCPVisiblePacket
import Mathlib.Tactic

/-! Restrict the two compact encodings to their exact visible supports. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeVisibleKeys

open ProjectionPCPFieldSampler ProjectionPCPFieldBitExplicitGame
open ProjectionPCPFieldBitNativeCoordinateCodec ProjectionPCPFieldBitNativeVisibleValidity
open ProjectionPCPShortNativeVisibleCodec ProjectionPCPShortNativeRowCodec
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open ProjectionPCPVisiblePacket ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPNativeTicketTable

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
  (e : F ≃ Fin q) (word : F ↪ List Bool)

local notation "X" => AliceName basis C read hs hRead sign
local notation "Y" => BobName basis C read hs hRead sign
local notation "W" => coordinateWire (k := k) (m := m) (ℓ := ℓ) (s := s) e word
local notation "L" => validCoordinate (k := k) (s := s) C

set_option maxHeartbeats 1000000 in
-- Keep the dependent memberships as proof fields of the compact question encoders.
def aliceKey : X ↪ Key where
  toFun x := rowWireEncoding (rowWire W x.val)
  inj' x y h := by
    apply Subtype.ext
    exact rowWire_injOn L W (coordinateWire_injective_on e word C)
      (actualAlice_valid basis C read hs hRead sign x)
      (actualAlice_valid basis C read hs hRead sign y)
      (rowWireEncoding.injective h)

set_option maxHeartbeats 1000000 in
-- This encoding never receives a slot or the hidden branch sampling coins.
def bobKey : Y ↪ Key where
  toFun y := coordEncoding (W y.val)
  inj' x y h := by
    apply Subtype.ext
    exact coordinateWire_injective_on e word C
      (actualBob_valid basis C read hs hRead sign x)
      (actualBob_valid basis C read hs hRead sign y)
      (coordEncoding.injective h)

def actualColumn (x : X) (y : Y) (a : Fin 4) : Bool :=
  binaryBit (projectedBit x.val y.val a)

def jointlyEncoded : X × Y ↪ Key :=
  @packetKey X Y (aliceKey basis C read hs hRead sign e word)
    (bobKey basis C read hs hRead sign e word) (actualColumn basis C read hs hRead sign)

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeVisibleKeys
