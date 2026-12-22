module

public import Papers.LowTotalDegree.BCSHalting.CornerSignIdentities
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedKills
import Mathlib.Tactic

/-! A sign representative of the actual marked word supplies the same
rank-normalized detecting score used during component selection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedDetector

open Turing Filter Matrix Finset MatrixMachineWitness
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills
open CornerBasisTransfer CornerWordTransport CornerWordLocalEnvelope CornerProjectedBudget
open CornerSignIdentities UniformWordProjections SlofstraSixRows TracialUnitaryQuotient
open HaltingGroupWitness (value)
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) {Y : ℕ → Type} [∀ i, Fintype (Y i)]
local notation "M" i => Matrix (Fin (N a i)) (Fin (N a i)) ℂ

def detect (Q : (i : ℕ) → Y i → M i) (Z : Seqs (N a)) (i : ℕ) (y : Y i) : ℝ :=
  ‖((Z i : M i) - 1) * Q i y‖ ^ 2 / (Q i y).trace.re

theorem detect_cap (Q : (i : ℕ) → Y i → M i) (Z : Seqs (N a)) (i : ℕ) (y : Y i)
    (hp : Partition (Q i)) (hn : Q i y ≠ 0) : detect a Q Z i y ≤ 4 := by
  let (j : ℕ) : Nonempty (Fin (N a j)) := Fin.pos_iff_nonempty.mp (a j).dim_pos
  have htrace := trace_pos Q i y hp hn
  have hM : ‖((Z i : M i) - 1) * Q i y‖ ≤ 2 * ‖Q i y‖ := by
    rw [Matrix.sub_mul, one_mul]
    apply (norm_sub_le _ _).trans
    rw [frobenius_unitary_mul (Z i), two_mul]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hM 2
  have hN : ‖Q i y‖ ^ 2 = (Q i y).trace.re := by
    rw [PolarCornerError.norm_sq_gram, (hp.pos y).isHermitian.eq, hp.idem]
  unfold detect
  apply (div_le_iff₀ htrace).2
  rw [mul_pow, hN] at hs
  norm_num at hs
  exact hs

theorem detect_average (Q : (i : ℕ) → Y i → M i) (Z : Seqs (N a)) (i : ℕ)
    (hp : Partition (Q i)) (hn : ∀ y, Q i y ≠ 0) :
    (∑ y, mass (Q i y) * detect a Q Z i y) = hsDistance (Z i) 1 ^ 2 := by
  let (j : ℕ) : Nonempty (Fin (N a j)) := Fin.pos_iff_nonempty.mp (a j).dim_pos
  have hh := weighted_cost Q (fun t (_ : Unit) => (Z t : M t) - 1) i hp
    (fun y => (trace_pos Q i y hp (hn y)).ne')
  simpa only [cost, Fintype.sum_unique, detect, hsDistance, div_pow, Fintype.card_fin,
    Real.sq_sqrt (Nat.cast_nonneg _), OneMemClass.coe_one] using hh

theorem detect_measured (Q : (i : ℕ) → Y i → M i) (Z : Seqs (N a)) (i : ℕ) (y : Y i)
    (hp : Partition (Q i)) (hn : Q i y ≠ 0) (B : CornerCoordinates (Q i y))
    (hZ : Commute (Z i : M i) (Q i y)) :
    hsDistance (cornerUnitary B (CornerSignIdentities.restrict (Q i y)
      (hp.pos y).isHermitian (hp.idem y) (Z i) hZ)) 1 ^ 2 = detect a Q Z i y := by
  let (j : ℕ) : Nonempty (Fin (N a j)) := Fin.pos_iff_nonempty.mp (a j).dim_pos
  have htrace := trace_pos Q i y hp hn
  rw [← unitary_identity B (hp.pos y).isHermitian (hp.idem y),
    hsDistance_corners B htrace (a i).dim_pos, div_pow, Real.sq_sqrt htrace.le]
  unfold detect
  change ‖(Z i : M i) * Q i y - Q i y‖ ^ 2 / (Q i y).trace.re = _
  rw [Matrix.sub_mul, one_mul]

theorem detecting_mean (l : Filter ℕ) (Q : (i : ℕ) → Y i → M i) (Z : Seqs (N a))
    (hp : ∀ i, Partition (Q i)) (hn : ∀ i y, Q i y ≠ 0)
    (hMark : q l (N a) Z = q l (N a) (fun i => value (a i).unitary (markedWord (n + 1)))) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ l (𝓝 0) ∧
      ∀ i, 1 / 4 - ζ i ≤ ∑ y, mass (Q i y) * detect a Q Z i y := by
  let W : Seqs (N a) := fun i => value (a i).unitary (markedWord (n + 1))
  let e (i : ℕ) := hsDistance (W i) (Z i)
  have he : Tendsto e l (𝓝 0) := (q_eq_iff l _ _ _).1 hMark.symm
  refine ⟨e, he, ?_⟩
  intro i
  rw [detect_average a Q Z i (hp i) (hn i)]
  let x := hsDistance (Z i) 1
  have ht : 1 / 2 ≤ e i + x :=
    (a i).mark.trans (hsDistance_triangle (W i) (Z i) 1)
  change 1 / 4 - e i ≤ x ^ 2
  nlinarith only [sq_nonneg (x - 1 / 2), ht]

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedDetector
