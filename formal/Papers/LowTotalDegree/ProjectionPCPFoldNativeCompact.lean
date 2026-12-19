module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeBounds
public import Papers.LowTotalDegree.ProjectionPCPCompactNativeModel
import Mathlib.Tactic

/-! The exact compact Gap-3SAT tickets compiled to the native XOR/Bell
wire satisfy the quantitative source promises. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeCompact

open Cslib.Logic.PL Cslib.Complexity QuantumParallelRepetition
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPNativeTicketTable
open ProjectionPCPCompactGame ProjectionPCPCompactCNF ProjectionPCPCompactNativeModel
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters ProjectionPCPFieldFromFormula
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeVisibleKeys ProjectionPCPFieldBitExplicitGame
open ProjectionPCPShortNativeReadback ProjectionPCPNativeHardness ProjectionPCPGap
open ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeTable ProjectionPCPFoldNativeBounds
open ProjectionPCPFoldNativeValues ProjectionPCPFoldAmplification

variable (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)
  (v : Vector Bit (fieldBits (size φ) + 1))
  (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))
  [Fact (Irreducible (Modulus v))]

local notation "N" => size φ
local notation "F" => AdjoinRoot (Modulus v)

local instance : Finite F :=
  Finite.of_equiv (Fin (Modulus v).natDegree → Bit)
    (AdjoinRoot.powerBasisAux (Fact.out : Irreducible (Modulus v)).ne_zero).equivFun.symm.toEquiv
local instance : Fintype F := Fintype.ofFinite (α := F)
local instance : DecidableEq F := Classical.decEq _

local notation "BAS" => ProjectionPCPCompactNativeModel.basis φ v hm hd
local notation "C" => config φ v hm hd hφ h₃
local notation "RD" => ProjectionPCPCompactNativeModel.read φ v hm hd
local notation "H1" => read_one φ v hm hd
local notation "INNER" => ProjectionPCPShortChosenGame.chosen_inner N (size_gt_two φ hφ)
local notation "OUTER" => outer_pos N (size_gt_two φ hφ)
local notation "SIGN" => formulaSigns (formula φ) (width φ h₃)
local notation "E" => ProjectionPCPCompactNativeModel.labels φ v hm hd
local notation "W" => word φ v hm hd
local notation "X" => AliceName BAS C RD INNER H1 SIGN
local notation "Y" => BobName BAS C RD INNER H1 SIGN

def project (x : X) (y : Y) (a : Fin 4) : Bit := projectedBit x.val y.val a

set_option maxHeartbeats 1800000 in
-- The exact native ticket tuple and the corresponding finite model have the same supports.
theorem folded_compact_native (ts : Tickets) (h : ts.Perm (tickets φ v hm hd hφ h₃))
    (k : ℕ) (p : ℚ) (K : FixedKernel k (1 - 2 * p)) (ε η : ℝ)
    (hp : 0 < (p : ℝ)) (hpe : (p : ℝ) ≤ ε) (hp₁ : (p : ℝ) < 1 / 2) (hη : 0 ≤ η)
    (hrep : RepetitionBound k absGap (1 - 2 * (p : ℝ)) η) :
    let V := foldTable k (kernelRows K) (table ts)
    Normalized V ∧ BddAbove (nativeBiasSet V) ∧
      (φ.Satisfiable → HasClassical V (1 - ε) ∧ 1 - 2 * ε ≤ nativeBellValue V) ∧
      (φ ∈ (NonemptyGap (1 - gamma₀)).no →
        nativeBellValue V ≤ η ∧ nativeXorValue V ≤ (1 + η) / 2) := by
  let G := compactGame φ v hm hd hφ h₃
  let P := project φ hφ h₃ v hm hd
  have hP (x : X) (y : Y) (a : Fin 4) :
      P x y a = if actualColumn BAS C RD INNER H1 SIGN x y a then 1 else 0 := by
    exact (binaryBit.symm_apply_apply (P x y a)).symm
  have hG (x : X) (y : Y) (a : Fin 4) (b : Bit) :
      G.predicate x y a b = true ↔ b = P x y a := by
    change decide (P x y a = b) = true ↔ b = P x y a
    rw [decide_eq_true_eq, eq_comm]
  have hℓ : 0 < (formula φ).length := by rwa [length_eq]
  obtain ⟨hnorm, hbd, hY, hN⟩ := native_folded_bounds G
    (aliceKey BAS C RD INNER H1 SIGN E W) (bobKey BAS C RD INNER H1 SIGN E W)
    (actualColumn BAS C RD INNER H1 SIGN) ts
    (encoded_positive BAS C RD INNER H1 SIGN E W ts h)
    (encoded_support BAS C RD INNER H1 SIGN E W ts h)
    (encoded_mass BAS C RD INNER H1 SIGN E W ts h (bits_two N) OUTER hℓ
      (nativeCard_large φ v hm hd))
    P hP hG k p K ε η absGap hp hpe hp₁ hη hrep
  refine ⟨hnorm, hbd, fun ht => hY (compact_perfect φ v hm hd hφ h₃ ht), ?_⟩
  intro hn
  apply hN
  apply (compact_gap φ v hm hd hφ h₃).trans
  apply sub_le_sub_left
  have hγ : 1 - gamma₀ < 1 := by linarith [gamma₀_pos]
  have hU := ((mem_no_GapExactThreeSAT hγ).mp hn.1).2
  unfold absGap ProjectionPCPShortGap.gap
  exact div_le_div_of_nonneg_right (by linarith) (by
    unfold BCSHalting.sharpBlockConstant
    positivity)

end Papers.LowTotalDegree.ProjectionPCPFoldNativeCompact
