module

public import Papers.LowTotalDegree.BCSHalting.PrecisionReplayConstantColumn
public import Papers.LowTotalDegree.BCSHalting.PrecisionGermCharacteristic
import Mathlib.Tactic

/-! The constant free-ring inclusion commutes with the actual
binary general linear action on columns. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionBinaryConstantInclusion

open Filter Matrix MatrixMachineWitness PrecisionRoundedGateReplay
open PrecisionReplayConstantColumn PrecisionConstantGerm BinaryLinearElementary
open FourRelatorCompiler (equations witness)

variable (l : Filter ℕ) [l.NeBot] (T : ℕ → Wang.TileSet)
local notation "B" => gateRing l T
local notation "incl" => constantCoeff l (fun k z => equations (T k) z) (fun _ : ℕ => witness)

local instance : CharP B 2 :=
  PrecisionGermCharacteristic.subring_charP l B

theorem constant_scalar (u : ZMod 2) :
    incl (scalarEmbedding (A := A) u) = scalarEmbedding (A := B) u := by
  fin_cases u
  · change incl (scalarEmbedding (A := A) 0) = scalarEmbedding (A := B) 0
    rw [map_zero, map_zero, map_zero]
  · change incl (scalarEmbedding (A := A) 1) = scalarEmbedding (A := B) 1
    rw [map_one, map_one, map_one]

theorem includeConstant_binaryGL {I : Type} [Fintype I] [DecidableEq I]
    (M : (Matrix I I (ZMod 2))ˣ) :
    includeConstant l T I (binaryGL M) = binaryGL M := by
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  change incl (scalarEmbedding (A := A) (M.val i j)) = scalarEmbedding (A := B) (M.val i j)
  exact constant_scalar l T (M.val i j)

end Papers.LowTotalDegree.BCSHalting.PrecisionBinaryConstantInclusion
