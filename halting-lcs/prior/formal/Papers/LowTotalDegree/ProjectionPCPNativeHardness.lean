module

public import Papers.LowTotalDegree.ProjectionPCPCompactNativeModel
public import Papers.LowTotalDegree.ProjectionPCPProjectionPromise
import Mathlib.Tactic

/-! The sole remaining premise of the source reduction is the exact
polynomial-time enumeration of the actual private tickets. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPNativeHardness

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity QuantumParallelRepetition
open ProjectionPCPCompactGame ProjectionPCPGap ProjectionPCPFieldBitChosenField
open ProjectionPCPShortTables ProjectionPCPNativeTicketTable ProjectionPCPProjectionPromise
open ProjectionPCPFieldBitNativeCodec ProjectionPCPCompactNativeModel

/-- The logical specification of a native emitter concerns the original
sampler, not the game value, promised output, or the hardness conclusion. -/
def ExactEmitter (emit : CNF ℕ → Tickets) : Prop :=
  ∀ (φ : CNF ℕ) (hn : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3),
    ∃ (v : Vector Bit (fieldBits (size φ) + 1))
      (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))
      (hi : Fact (Irreducible (Modulus v))),
    (emit φ).Perm (@tickets φ v hm hd hi hn h₃)

def absGap : ℝ := ProjectionPCPShortGap.gap gamma₀

theorem absGap_pos : 0 < absGap := ProjectionPCPShortGap.gap_pos gamma₀_pos

theorem npHard_of_exact_emitter (emit : CNF ℕ → Tickets)
    (htime : ComputableInPolyTime emit encCNF ticketsEncoding) (hex : ExactEmitter emit) :
    PromiseProblem.NPHard wireEncoding (problem absGap absGap_pos) := by
  apply nonempty_gap_npHard.trans
  refine ⟨fun φ => table (emit φ), table_polytime.comp htime, ?_, ?_⟩
  · intro φ hyes
    have hy := hyes.1
    rw [yes_GapExactThreeSAT] at hy
    have hφ : 0 < φ.length := List.length_pos_of_ne_nil hyes.2
    obtain ⟨v, hm, hd, hi, ht⟩ := hex φ hφ hy.1
    let _ := hi
    let I := emittedIso φ v hm hd hφ hy.1 (emit φ) ht
    exact ⟨_, I.perfect_iff.mp (compact_perfect φ v hm hd hφ hy.1 hy.2)⟩
  · intro φ hno
    have hg : 1 - gamma₀ < 1 := by linarith [gamma₀_pos]
    obtain ⟨h₃, hbound⟩ := (mem_no_GapExactThreeSAT hg).mp hno.1
    have hφ : 0 < φ.length := List.length_pos_of_ne_nil hno.2
    obtain ⟨v, hm, hd, hi, ht⟩ := hex φ hφ h₃
    let _ := hi
    let I := emittedIso φ v hm hd hφ h₃ (emit φ) ht
    refine ⟨_, I.value_eq ▸ (compact_gap φ v hm hd hφ h₃).trans ?_⟩
    apply sub_le_sub_left
    unfold absGap ProjectionPCPShortGap.gap
    exact div_le_div_of_nonneg_right (by linarith) (by
      unfold BCSHalting.sharpBlockConstant
      positivity)

end Papers.LowTotalDegree.ProjectionPCPNativeHardness
