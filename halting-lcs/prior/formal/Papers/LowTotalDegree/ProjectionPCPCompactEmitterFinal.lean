module

public import Papers.LowTotalDegree.ProjectionPCPCompactEmitterGlue
public import Papers.LowTotalDegree.ProjectionPCPCompactNativePayloadExact
public import Papers.LowTotalDegree.ProjectionPCPNativeHardness
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulusCorrect
public import Papers.LowTotalDegree.ProjectionPCPShortNativeTicketPermutation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactEmitterFinal

open Cslib.Logic.PL
open Papers.LowTotalDegree.Tuple
open ProjectionPCPCompactGame ProjectionPCPCompactCNF ProjectionPCPCompactNativeModel
open ProjectionPCPCompactNativeSetup ProjectionPCPCompactEmitterGlue
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeModulus
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDrawMass ProjectionPCPFieldBitNativeDrawCodec
open ProjectionPCPFieldFromFormula ProjectionPCPShortNativePayload
open ProjectionPCPNativeTicketTable ProjectionPCPShortNativeTicketPermutation
open ProjectionPCPFieldBitNativeDrawLayout ProjectionPCPFieldBitNativeDrawDenominator
open ProjectionPCPCompactNativeCounts ProjectionPCPFieldBitNativeQuestionExact
open ProjectionPCPCompactNativePayloadExact ProjectionPCPNativeHardness

variable (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)
  (v : Vector (ZMod 2) (fieldBits (size φ) + 1))
  (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))
  [Fact (Irreducible (Modulus v))]

local notation "N" => size φ
local notation "F" => AdjoinRoot (Modulus v)
local notation "C" => config φ v hm hd hφ h₃
local notation "E" => labels φ v hm hd
local notation "W" => word φ v hm hd
local notation "B" => basis φ v hm hd
local notation "RD" => ProjectionPCPCompactNativeModel.read φ v hm hd
local notation "R1" => read_one φ v hm hd
local notation "INNER" => ProjectionPCPShortChosenGame.chosen_inner N (size_gt_two φ hφ)
local notation "SIGN" => formulaSigns (formula φ) (width φ h₃)

local instance : Finite F :=
  Finite.of_equiv (Fin (Modulus v).natDegree → ZMod 2)
    (AdjoinRoot.powerBasisAux (Fact.out : Irreducible (Modulus v)).ne_zero).equivFun.symm.toEquiv
local instance : Fintype F := Fintype.ofFinite (α := F)
local instance : DecidableEq F := Classical.decEq _

local notation "D" => Draw F (outerDim N) (List.length (formula φ)) (innerDim N)
local notation "S" => semanticDraw B C RD INNER R1 SIGN E W

set_option maxHeartbeats 1400000 in
-- Only the first per-draw comparison is a premise; all mass reindexing is concrete.
theorem perm_from_pointwise (hLead : v.get (Fin.last (fieldBits N)) = 1)
    (hMod : chosenModulus N = some (residueBoolWord v))
    (hLocal : ∀ r : D, 0 < drawMass C r →
      (emitDraw (prepareFor (φ, residueBoolWord v), drawWire E W r)).Perm (S r)) :
    (compiledTickets φ).Perm (tickets φ v hm hd hφ h₃) :=
  compiled_perm_of_local φ hφ h₃ v hm hd hLead hMod S hLocal
    (semanticTickets_perm B C RD INNER R1 SIGN E W)

set_option maxHeartbeats 900000 in
-- Normalize only the explicit preparation tuple, keeping all field data fixed.
theorem concrete_local (hLead : v.get (Fin.last (fieldBits N)) = 1) (r : D)
    (hr : 0 < drawMass C r) :
    (emitDraw (prepareFor (φ, residueBoolWord v), drawWire E W r)).Perm (S r) := by
  let cs := counts (formulaLayout (φ, residueBoolWord v))
  have hcs : cs = actualCounts C (innerDim N) := counts_exact φ hφ h₃ v hm hd hLead
  change (emitDraw ((rawSetup φ v, cs), drawWire E W r)).Perm (S r)
  exact emitDraw_perm φ v hm hd hφ h₃ hLead cs hcs r (positiveDraw_allowed C r hr)

section
omit [Fact (Irreducible (Modulus v))]

theorem exactEmitter : ExactEmitter compiledTickets := by
  intro φ hφ h₃
  have hn := size_gt_two φ hφ
  obtain ⟨v, hv, hm, hi, hd, hlead⟩ :=
    ProjectionPCPFieldBitNativeModulusCorrect.chosenModulus_is_field hn
  let hF : Fact (Irreducible (Modulus v)) := ⟨hi⟩
  let _ := hF
  exact ⟨v, hm, hd, hF, perm_from_pointwise φ hφ h₃ v hm hd hlead hv
    (concrete_local φ hφ h₃ v hm hd hlead)⟩

end

end Papers.LowTotalDegree.ProjectionPCPCompactEmitterFinal
