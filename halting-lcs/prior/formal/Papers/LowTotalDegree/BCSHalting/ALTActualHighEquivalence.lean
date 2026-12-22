module

public import Papers.LowTotalDegree.BCSHalting.ALTActualHighBridge
public import Papers.LowTotalDegree.BCSHalting.ALTBoundedScalarPinch
import Mathlib.Tactic

/-! High spectral rectangles on the retained nonzero blocks form an
equivalence relation, once the complementary spectral bound is supplied
by the actual rectangular eigenbasis. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualHighEquivalence

open Matrix Round ALTFiniteExpandingPartition ALTMatrixSmoothing ALTActualAllBadEdges
open ALTActualHighBridge ALTActualHighTransitivity ALTDiagonalPowerDecay ALTBoundedScalarPinch
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

def High (U : k → unitary M) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
    (N : ℕ) (ρ : ℝ) (i j : Fin D.kept ⊕ Fin D.discarded) : Prop :=
  ∃ v : M, v ≠ 0 ∧ D.block i * v = v ∧ v * D.block j = v ∧
    ‖v‖ ^ 2 = ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ) ∧
      ∃ lam : ℝ, 1 - ρ ≤ lam ∧ (transition D.units ^ N) v = lam • v

omit [Nonempty d] in
theorem high_refl (U : k → unitary M) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
    (N : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (i : Fin D.kept ⊕ Fin D.discarded) (hi : D.block i ≠ 0) :
    High U gap edit D N ρ i i := by
  have hp := D.block_projection i
  refine ⟨D.block i, hi, hp.2, hp.2, ?_, 1, by linarith, ?_⟩
  · rw [max_self]
    exact norm_proj_sq _ hp
  · rw [one_smul]
    exact power_fixes_corner D.units _ hp.1 (fun j => D.reduce j i) N

omit [Nonempty d] [Nonempty k] in
theorem high_symm (U : k → unitary M) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
    (N : ℕ) (ρ : ℝ) (i j : Fin D.kept ⊕ Fin D.discarded) (h : High U gap edit D N ρ i j) :
    High U gap edit D N ρ j i := by
  obtain ⟨v, hV, hL, hR, hNorm, lam, hLam, hEig⟩ := h
  refine ⟨vᴴ, ?_, ?_, ?_, ?_, lam, hLam, ?_⟩
  · intro h
    exact hV (by simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose h)
  · simpa only [Matrix.conjTranspose_mul, (D.block_projection j).1] using
      congrArg Matrix.conjTranspose hR
  · simpa only [Matrix.conjTranspose_mul, (D.block_projection i).1] using
      congrArg Matrix.conjTranspose hL
  · rw [Matrix.frobenius_norm_conjTranspose, max_comm]
    exact hNorm
  · rw [power_adj, hEig, Matrix.conjTranspose_smul, star_trivial]

theorem high_trans (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (N : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 65536)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4)
    (i j l : Fin D.kept ⊕ Fin D.discarded)
    (hi : D.block i ≠ 0) (hj : D.block j ≠ 0) (hl : D.block l ≠ 0)
    (hLow : ¬High U gap edit D N ρ i l → ∀ X : M, D.block i * X = X → X * D.block l = X →
      ‖(transition D.units ^ N) X‖ ≤ ρ * ‖X‖)
    (hij : High U gap edit D N ρ i j) (hjl : High U gap edit D N ρ j l) :
    High U gap edit D N ρ i l := by
  by_contra hNo
  have hSmall' : ρ ≤ 1 / 8 := by linarith
  have hi' : 0 < (D.block i).rank := by
    have h := ALTMaximalBadFamily.trace_ge_one
      ⟨(D.block_projection i).1, (D.block_projection i).2⟩ hi
    have hTr := ALTSpectralRankTrace.rank_proj_trace _
      (D.block_projection i).1 (D.block_projection i).2
    have ht : 0 < ((D.block i).rank : ℝ) := zero_lt_one.trans_le (h.trans_eq hTr.symm)
    exact_mod_cast ht
  obtain ⟨x, _, hxL, hxR, hxN, xlam, hxLam, hxE⟩ := hij
  obtain ⟨y, _, hyL, hyR, hyN, ylam, hyLam, hyE⟩ := hjl
  obtain ⟨hxRank, A, hxEnergy⟩ := high_bridge_of_eigenvector U gap edit hgap D i j hi hj
    N x hxL hxR hxN xlam ρ hρ hSmall' hσ hxLam hxE
  obtain ⟨hyRank, B, hyEnergy⟩ := high_bridge_of_eigenvector U gap edit hgap D j l hj hl
    N y hyL hyR hyN ylam ρ hρ hSmall' hσ hyLam hyE
  exact high_bridge_transitivity D.units N (D.block i) (D.block j) (D.block l)
    (D.block_projection j) A B hi' ρ hρ hSmall hxRank hyRank hxEnergy hyEnergy (hLow hNo)

end Papers.LowTotalDegree.BCSHalting.ALTActualHighEquivalence
