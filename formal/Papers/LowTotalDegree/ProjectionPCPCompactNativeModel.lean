module

public import Papers.LowTotalDegree.ProjectionPCPCompactNativeGrid
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldOrder
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeClauseMasks
public import Papers.LowTotalDegree.ProjectionPCPActualDecodedWire
import Mathlib.Tactic

/-! The precise field, placements and bases used by the native ticket
emitter. No comparison with a differently chosen Galois-field basis is needed. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeModel

open Cslib.Logic.PL QuantumParallelRepetition Polynomial
open ProjectionPCPCompactGame ProjectionPCPCompactCNF ProjectionPCPCompactNativeGrid
open ProjectionPCPChosenParameters ProjectionPCPFieldBitChosenField
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeFieldOrder ProjectionPCPFieldBitNativeClauseMasks
open ProjectionPCPFieldFromFormula ProjectionPCPFieldBitExplicitGame ProjectionPCPShortTables
open ProjectionPCPShortFormulaPerfect ProjectionPCPShortExplicitEndpoint
open ProjectionPCPShortDeterministicSupport ProjectionPCPShortXORInputs
open ProjectionPCPShortNativeReadback ProjectionPCPNativeTicketTable
open ProjectionPCPActualDecodedWire ProjectionPCPDecodedWire ProjectionPCPSupportGameIso

variable (φ : CNF ℕ)
  (v : Vector Bit (fieldBits (size φ) + 1))
  (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))

local notation "N" => size φ
local notation "K" => fieldBits N
local notation "F" => AdjoinRoot (Modulus v)

def labels : F ≃ Fin (fieldSize N) := fieldLabel v hm hd

def word : F ↪ List Bool := encodedFieldWord v hm hd

def nodes3 : Fin 3 ↪ F :=
  (Fin.castLEEmb (show 3 ≤ fieldSize N from by
    exact (by decide : 3 ≤ 4).trans ((card_field N) ▸ (card_large N).le))).trans
      (labels φ v hm hd).symm.toEmbedding

def nodes4 : Fin 4 ↪ F :=
  (Fin.castLEEmb (show 4 ≤ fieldSize N from (card_field N) ▸ (card_large N).le)).trans
      (labels φ v hm hd).symm.toEmbedding

def basis : F ≃ₗ[Bit] (Fin K → Bit) := coefficientBasis v hm hd

def read : F →ₗ[Bit] Bit := firstCoeff v hm hd (by have := bits_two N; omega)

theorem read_one : read φ v hm hd 1 = 1 := firstCoeff_one v hm hd _

variable [Fact (Irreducible (Modulus v))]

local instance : Finite F :=
  Finite.of_equiv (Fin (Modulus v).natDegree → Bit)
    (AdjoinRoot.powerBasisAux (Fact.out : Irreducible (Modulus v)).ne_zero).equivFun.symm.toEquiv
local instance : Fintype F := Fintype.ofFinite (α := F)
local instance : DecidableEq F := Classical.decEq _

include hm hd in
theorem card_native : Fintype.card F = fieldSize N := by
  simpa using Fintype.card_congr (labels φ v hm hd)

variable (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)

local notation "P" => formula φ
local notation "WIDTH" => width φ h₃
local notation "SIGN" => formulaSigns P WIDTH
local notation "SITE" => (fun x => nativeFieldGrid φ hφ v hm hd ∘ nativePlace φ hφ x)
local notation "INNER" => ProjectionPCPShortChosenGame.chosen_inner N (size_gt_two φ hφ)
local notation "OUTER" => outer_pos N (size_gt_two φ hφ)

def config : ProjectionPCPFieldSampler.Config F (outerDim N) (P).length (fieldSize N) :=
  formulaConfig P WIDTH SITE (labels φ v hm hd)
    (nodes3 φ v hm hd) (nodes3 φ v hm hd).injective
    (nodes4 φ v hm hd) (nodes4 φ v hm hd).injective

local notation "C" => config φ v hm hd hφ h₃
local notation "BAS" => basis φ v hm hd
local notation "RD" => read φ v hm hd
local notation "R1" => read_one φ v hm hd

include hm hd in
theorem nativeCard_large : 4 < Fintype.card F := by
  rw [card_native φ v hm hd, ← card_field N]
  exact card_large N

def compactGame :=
  game BAS C RD INNER R1 SIGN (bits_two N) OUTER (by rwa [length_eq]) (nativeCard_large φ v hm hd)

def tickets : Tickets :=
  @canonicalTickets F _ _ _ _ (outerDim N) (P).length (fieldSize N) (innerDim N) K
    BAS C RD INNER R1 SIGN (labels φ v hm hd) (word φ v hm hd)

set_option maxHeartbeats 1600000 in
-- Instantiate the exact finite geometry with the native field basis and grid.
theorem compact_perfect (h : φ.Satisfiable) : PerfectPolicy (compactGame φ v hm hd hφ h₃) := by
  have hpos : 0 < (P).length := by rwa [length_eq]
  obtain ⟨a, b, hwin⟩ := finite_perfect P hpos WIDTH (nativePlace φ hφ)
    (nativeFieldGrid φ hφ v hm hd) (labels φ v hm hd)
    (nodes3 φ v hm hd) (nodes3 φ v hm hd).injective
    (nodes4 φ v hm hd) (nodes4 φ v hm hd).injective OUTER INNER BAS RD R1
    (bits_two N) (nativeCard_large φ v hm hd) (nativeFieldGrid φ hφ v hm hd).injective
    (cubic_lt N) ((satisfiable_iff φ).mpr h)
  exact ⟨a, b, predicate_of_perfect _ a b hwin⟩

set_option maxHeartbeats 1600000 in
-- The same numerical field bounds apply independently of field labels and basis.
theorem compact_gap : entangledValue (compactGame φ v hm hd hφ h₃) ≤
    1 - ProjectionPCPShortGap.gap φ.unsatVal := by
  have hpos : 0 < (P).length := by rwa [length_eq]
  have hcard : Fintype.card F = Fintype.card (ProjectionPCPChosenParameters.F N) :=
    (card_native φ v hm hd).trans (card_field N).symm
  have h1 := hcard.symm ▸ field_decode N
  have h2 := hcard.symm ▸ field_decode_restriction N
  have hg := finite_gap P hpos WIDTH SITE (labels φ v hm hd)
    (nodes3 φ v hm hd) (nodes3 φ v hm hd).injective
    (nodes4 φ v hm hd) (nodes4 φ v hm hd).injective OUTER INNER BAS RD R1
    (bits_two N) (nativeCard_large φ v hm hd) h1 h2
  rw [unsatVal_eq] at hg
  exact hg

variable (ts : Tickets) (ht : ts.Perm (tickets φ v hm hd hφ h₃))

include ht in
theorem emitted_valid : Valid (table ts) :=
  wireValid BAS C RD INNER R1 SIGN (labels φ v hm hd) (word φ v hm hd) ts ht
    (bits_two N) OUTER (by rwa [length_eq]) (nativeCard_large φ v hm hd)

include ht in
def emittedIso : SupportIso (compactGame φ v hm hd hφ h₃)
    (asGame binaryBit (table ts) (emitted_valid φ v hm hd hφ h₃ ts ht)) :=
  wireIso BAS C RD INNER R1 SIGN (labels φ v hm hd) (word φ v hm hd) ts ht
    (bits_two N) OUTER (by rwa [length_eq]) (nativeCard_large φ v hm hd)

end Papers.LowTotalDegree.ProjectionPCPCompactNativeModel
