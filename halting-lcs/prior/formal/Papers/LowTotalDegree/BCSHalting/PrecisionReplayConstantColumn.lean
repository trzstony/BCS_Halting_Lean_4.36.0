module

public import Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateReplay
public import Papers.LowTotalDegree.BCSHalting.PrecisionConstantGerm
public import Papers.LowTotalDegree.BCSHalting.BinaryCoordinateStabilizer
import Mathlib.Tactic

/-! The fixed free-algebra column, included into the actual germ
elementary group, maps into its full germ column. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionReplayConstantColumn

open Filter Matrix MatrixMachineWitness CorrectedCodeMatrixAction
open PrecisionRoundedGateReplay PrecisionConstantGerm PrecisionCanonicalCenterRoots
open BinaryCoordinateStabilizer EJPOneProjection MatrixSOSKazhdanInputs
open FourRelatorCompiler (equations witness)

variable (l : Filter ℕ) (T : ℕ → Wang.TileSet)
local notation "B" => gateRing l T

variable (I : Type) [Fintype I] [DecidableEq I]

def includeConstant : elementary I A →* elementary I B :=
  (Subgroup.inclusion (elementary_eq (I := I) (R := B)).ge).comp
    (constantEL l (fun k z => equations (T k) z) (fun _ : ℕ => witness) I)

theorem includeConstant_root {i j : I} (hij : i ≠ j) (a : A) :
    includeConstant l T I (root i j hij a) =
      root i j hij (constantCoeff l (fun k z => equations (T k) z) (fun _ : ℕ => witness) a) := by
  apply Subtype.ext
  change (constantEL l (fun k z => equations (T k) z) (fun _ : ℕ => witness) I
    (root i j hij a)).val = (root i j hij
      (constantCoeff l (fun k z => equations (T k) z) (fun _ : ℕ => witness) a)).val
  rw [constantEL_root]
  rfl

theorem map_fixed_column_le (i : I) :
    (fixColumn (A := A) i).map (includeConstant l T I) ≤ fixColumn (A := B) i := by
  rw [Subgroup.map_le_iff_le_comap]
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨p, q, hpq, hiq, a, rfl⟩
  change includeConstant l T I (root p q hpq a) ∈ fixColumn i
  rw [includeConstant_root]
  exact root_mem_fixColumn p q i hpq hiq _

theorem includeConstant_columnGenerator (n : ℕ) (t : POneLetter (n + 1)) :
    (Subgroup.inclusion (elementary_eq (I := Fin (n + 1 + 3)) (R := B)).le)
      (includeConstant l T (Fin (n + 1 + 3)) (columnGenerator n t).val) =
      ElementaryGermAction.root l B
        (constantRoot n l (fun k z => equations (T k) z) (fun _ : ℕ => witness) t.val) := by
  apply Subtype.ext
  exact congrArg Subtype.val (constantEL_columnGenerator l (fun k z => equations (T k) z)
    (fun _ : ℕ => witness) n t)

end Papers.LowTotalDegree.BCSHalting.PrecisionReplayConstantColumn
