module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeValues
public import Papers.LowTotalDegree.ProjectionPCPFoldNativeLocalKeys
public import Papers.LowTotalDegree.ProjectionPCPFoldAmplification
import Mathlib.Tactic

/-! The native folded output realizes the actual real-valued XOR and
Bell game with independently encoded question names. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeExact

open Finset QuantumParallelRepetition ProjectionPCPShortTables ProjectionPCPShortXORInputs
open BCSHalting.ThreePlayerXORNative BCSHalting.ThreePlayerXORFolded
open ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeRepeated
open ProjectionPCPFoldNativeScore ProjectionPCPFoldNativeRealScore ProjectionPCPFoldNativeValues
open ProjectionPCPFoldNativeTable ProjectionPCPFoldNativeLocalKeys ProjectionPCPFoldNativeTickets
open ProjectionPCPFoldAmplification ProjectionPCPCompactXOR ProjectionPCPCompactBell
open ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect ProjectionPCPVisiblePacket

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (G : Game X Y (Fin 4) Bit) (xe : X ↪ Key) (ye : Y ↪ Key)
  (col : X → Y → Column) (ts : Tickets)
  (hp : ∀ t ∈ ts, 0 < t.2) (hs : ∀ t ∈ ts, ∃ e : X × Y, t.1 = packetKey xe ye col e)
  (hw : ∀ x y, (tableWeight (table ts) (packetKey xe ye col (x, y)) : ℝ) = G.questionWeight x y)
  (P : X → Y → Fin 4 → Bit) (hP : ∀ x y a, P x y a = if col x y a then 1 else 0)
  {k : ℕ} {r : ℚ} (K : FixedKernel k r)

local notation "V" => foldTable k (kernelRows K) (table ts)
local notation "R" => G.repeat k
local notation "RP" => ProjectionPCPFoldAmplification.repeatedProject P k

include hp hs hw hP in
def localScore : ExactLocalScore V R RP 0 0 (r : ℝ) where
  left := ⟨localKey xe 0, localKey_injective xe 0 xe.injective⟩
  middle := ⟨localKey ye 0, localKey_injective ye 0 ye.injective⟩
  right := ⟨localKey xe 0, localKey_injective xe 0 xe.injective⟩
  score c := by
    rw [nativeRealScore_foldTickets_eq_Bell G xe ye col ts hp hs hw P hP K]
    apply sum_congr rfl
    intro q _
    rw [foldedQuestions_local]
    rfl

include hp hs hw hP in
theorem native_values :
    nativeBellValue V = bellValue R RP 0 0 (r : ℝ) ∧
      nativeXorValue V = xorValue R RP 0 0 (r : ℝ) :=
  (localScore G xe ye col ts hp hs hw P hP K).values

end Papers.LowTotalDegree.ProjectionPCPFoldNativeExact
