module

public import Papers.LowTotalDegree.ProjectionPCPCompactNativeDrawExact
public import Papers.LowTotalDegree.ProjectionPCPCompactNativeSetup
import Mathlib.Tactic

/-! Compose the actual raw draw permutation with the local ticket
permutations and the mathematical short-coin rearrangement. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactEmitterGlue

open Cslib.Logic.PL Finset
open ProjectionPCPCompactCNF ProjectionPCPCompactGame ProjectionPCPCompactNativeModel
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters ProjectionPCPShortTables
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeModulus
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDrawMass ProjectionPCPFieldBitNativeDrawCodec
open ProjectionPCPCompactNativeDrawExact ProjectionPCPCompactNativeSetup
open ProjectionPCPFieldBitNativeDrawLayout
open ProjectionPCPNativeTicketTable ProjectionPCPNativeEmitterCompose
open ProjectionPCPShortNativePayload
open Papers.LowTotalDegree.Tuple

variable (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)
  (v : Vector Bit (fieldBits (size φ) + 1))
  (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))
  [Fact (Irreducible (Modulus v))]
  (hLead : v.get (Fin.last (fieldBits (size φ))) = 1)
  (hMod : chosenModulus (size φ) = some (residueBoolWord v))

local notation "N" => size φ
local notation "F" => AdjoinRoot (Modulus v)
local notation "E" => ProjectionPCPCompactNativeModel.labels φ v hm hd
local notation "W" => word φ v hm hd
local notation "M" => residueBoolWord v
local notation "C" => config φ v hm hd hφ h₃

local instance : Finite F :=
  Finite.of_equiv (Fin (Modulus v).natDegree → Bit)
    (AdjoinRoot.powerBasisAux (Fact.out : Irreducible (Modulus v)).ne_zero).equivFun.symm.toEquiv
local instance : Fintype F := Fintype.ofFinite (α := F)
local instance : DecidableEq F := Classical.decEq _

local notation "D" => Draw F (outerDim N) (List.length (formula φ)) (innerDim N)

def liveFieldList : List D := (univ.filter (fun r : D => 0 < drawMass C r)).toList

set_option maxHeartbeats 1300000 in
-- Exact enumeration is combined with pointwise permutations, not deduplication.
include hLead hMod in
theorem compiled_perm_of_local (sem : D → Tickets)
    (hLocal : ∀ r, 0 < drawMass C r →
      (emitDraw (prepareFor (φ, M), drawWire E W r)).Perm (sem r))
    (hSemantic : ((liveFieldList φ hφ h₃ v hm hd).flatMap sem).Perm
      (tickets φ v hm hd hφ h₃)) :
    (compiledTickets φ).Perm (tickets φ v hm hd hφ h₃) := by
  have hRaw := formulaDraws_perm φ hφ v hm hd hLead h₃ hMod
  let rs := liveFieldList φ hφ h₃ v hm hd
  change (formulaDraws φ).Perm (rs.map (drawWire E W)) at hRaw
  have h0 := emit_perm_of_draw_perm prepare formulaDraws emitDraw φ _ hRaw
  change (compiledTickets φ).Perm _ at h0
  rw [prepare_exact φ M hMod, List.flatMap_map] at h0
  refine h0.trans ((List.Perm.flatMap_left rs ?_).trans hSemantic)
  intro r hr
  have hp : 0 < drawMass C r := by
    simpa only [rs, liveFieldList, mem_toList, mem_filter, mem_univ, true_and] using hr
  exact hLocal r hp

end Papers.LowTotalDegree.ProjectionPCPCompactEmitterGlue
