module

public import Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCircuitGerms
public import Papers.LowTotalDegree.BCSHalting.PrecisionCompilerGermAction
import Mathlib.Tactic

/-! Every actual finite-circuit gate has its coordinate transvection in
the tested top list, even if the gate chosen varies arbitrarily with the index. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateAvailability

open MatrixMachineWitness FiniteMatrixSpecialization
open PrecisionCompilerGermAction PrecisionFiniteCircuitGerms PrecisionGateLists
open PrecisionTransvectionLists FiniteGateActionLaws
open MatrixGroupGeneration MatrixSOSKazhdanInputs
open HaltingGroupWitness (value)
open FourRelatorCompiler (equations witness)

variable (n : ℕ) (T : ℕ → Wang.TileSet) (depth : ℕ → ℕ)

local notation "f" => (fun k z => equations (T k) z)
local notation "w" => (fun _ : ℕ => witness)

set_option maxHeartbeats 1700000 in
-- A single raw transvection is a one-factor member of the compiler's actual list.
theorem gateRoot_mem_testCarrier (k : ℕ) (hk : 0 < depth k)
    (ij : OffDiagonal (n + 1 + 3)) (a : Gate (T k)) :
    transvectionUnit ij.val.1 ij.val.2 ij.property a.val ∈ testCarrier n f w depth k := by
  have hm := PrecisionGermGates.layer_monotone f w k (Nat.zero_le (depth k))
    (gate_mem_layer T k a.val a.property)
  obtain ⟨p, hp, he⟩ := hm
  have hVal : algebraEquiv.symm (ExecutableFreePolynomial.value p) = a.val :=
    algebraEquiv.symm_apply_eq.mpr he
  let t := elementaryWord (n + 1) ij p
  have ht : t ∈ elementaryWords (n + 1) (B (f k) (w k) (depth k)) :=
    (elementaryWords_spec _ _ _).mpr ⟨ij, p, hp, rfl⟩
  have hProd : t ∈ products (n + 1) (depth k) (B (f k) (w k) (depth k)) :=
    (products_spec _ _ _ _).mpr ⟨[t], by simp only [List.length_singleton]; omega,
      by simpa only [List.mem_singleton, forall_eq] using ht, by simp⟩
  refine ⟨canonicalP (n + 1) t, selected_products _ _ _ _ hProd, ?_⟩
  have hc := congrArg Subtype.val (canonicalP_spec (n + 1) t)
  change value (pValue (n + 1)) (canonicalP (n + 1) t) = value (pValue (n + 1)) t at hc
  rw [hc, show t = elementaryWord (n + 1) ij p from rfl, elementaryWord_value,
    hVal, MatrixMachineSubgroups.topEmbed_single]

end Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateAvailability
