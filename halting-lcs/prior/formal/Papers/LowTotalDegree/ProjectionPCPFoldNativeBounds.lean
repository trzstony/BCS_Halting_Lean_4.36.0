module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeExact
public import Papers.LowTotalDegree.ProjectionPCPFoldNativeNormalized
import Mathlib.Tactic

/-! Classical completeness and mixed-state entangled soundness of the
literal native folded output with one fixed conditional kernel. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeBounds

open QuantumParallelRepetition ProjectionPCPShortTables ProjectionPCPShortXORInputs
open ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeValues
open ProjectionPCPFoldNativeTable ProjectionPCPFoldNativeExact ProjectionPCPFoldAmplification
open ProjectionPCPFoldNativeNormalized BCSHalting.ThreePlayerXORNative
open ProjectionPCPCompactXOR ProjectionPCPCompactBell
open ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect ProjectionPCPVisiblePacket

def Normalized (w : NormalizedWire) : Prop :=
  0 < w.2 ∧ (w.1.map Prod.fst).Nodup ∧ (w.1.map (fun z => |(z.2 : ℚ) / w.2|)).sum = 1

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem native_folded_bounds (G : Game X Y (Fin 4) Bit) (xe : X ↪ Key) (ye : Y ↪ Key)
    (col : X → Y → Column) (ts : Tickets)
    (hp : ∀ t ∈ ts, 0 < t.2) (hs : ∀ t ∈ ts, ∃ e : X × Y, t.1 = packetKey xe ye col e)
    (hw : ∀ x y,
      (tableWeight (table ts) (packetKey xe ye col (x, y)) : ℝ) = G.questionWeight x y)
    (P : X → Y → Fin 4 → Bit) (hP : ∀ x y a, P x y a = if col x y a then 1 else 0)
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = P x y a)
    (k : ℕ) (p : ℚ) (K : FixedKernel k (1 - 2 * p)) (ε η gap : ℝ)
    (hp₀ : 0 < (p : ℝ)) (hpε : (p : ℝ) ≤ ε) (hp₁ : (p : ℝ) < 1 / 2)
    (hη : 0 ≤ η) (hrep : RepetitionBound k gap (1 - 2 * (p : ℝ)) η) :
    let V := foldTable k (kernelRows K) (table ts)
    Normalized V ∧ BddAbove (nativeBiasSet V) ∧
      (PerfectPolicy G → HasClassical V (1 - ε) ∧ 1 - 2 * ε ≤ nativeBellValue V) ∧
      (entangledValue G ≤ 1 - gap →
        nativeBellValue V ≤ η ∧ nativeXorValue V ≤ (1 + η) / 2) := by
  classical
  have hr : ((1 - 2 * p : ℚ) : ℝ) = 1 - 2 * (p : ℝ) := by push_cast; rfl
  let V := foldTable k (kernelRows K) (table ts)
  let Q := repeatedProject P k
  have hc := localScore G xe ye col ts hp hs hw P hP K
  have hh := repeatedGraph G P hG k
  have hρ : 0 < 1 - 2 * (p : ℝ) := by linarith
  have hρ₁ : 1 - 2 * (p : ℝ) < 1 := by linarith
  have hb := bddBias (G.repeat k) Q 0 0 _ hρ hρ₁ hh
  have hv := hc.values
  rw [hr] at hv
  obtain ⟨_, _, hy, hn⟩ := folded_bounds G P hG k p gap ε η hp₀ hpε hp₁ hη hrep
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact foldTickets_normalized G xe ye col ts hp hs hw P hP
      (hr.symm ▸ hρ) (hr.symm ▸ hρ₁.le) K
  · rw [hc.biasSet_eq, hr]
    exact hb
  · intro hg
    have he := perfect_repeat G k hg
    have h' := good_of_policy (G.repeat k) Q 0 0 hh (p : ℝ) ε hp₀ hpε hp₁ he
    exact ⟨hc.classical p ε hr h', hv.1.symm ▸ (hy hg).2⟩
  · intro hg
    exact ⟨hv.1.symm ▸ (hn hg).1, hv.2.symm ▸ (hn hg).2⟩

end Papers.LowTotalDegree.ProjectionPCPFoldNativeBounds
