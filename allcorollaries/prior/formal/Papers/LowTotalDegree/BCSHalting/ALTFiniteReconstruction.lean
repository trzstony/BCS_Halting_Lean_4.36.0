module

public import Papers.LowTotalDegree.BCSHalting.ALTCoordinateReconstructionTransfer
public import Papers.LowTotalDegree.BCSHalting.ALTCoordinateRetainedMass
public import Papers.LowTotalDegree.BCSHalting.ALTActualClassComparison
public import Papers.LowTotalDegree.BCSHalting.ALTClassCoverage
public import Papers.LowTotalDegree.BCSHalting.ALTCompletedRankData
public import Papers.LowTotalDegree.BCSHalting.ALTAssemblyUniformRate
import Mathlib.Tactic

/-! Produce the actual coordinate algebra with the uniform comparison
bound, using the high-class frames and the full complementary factor. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTFiniteReconstruction

open Matrix Round ALTMatrixSmoothing ALTClassFrames ALTFiniteClassIndex
open ALTCoordinateClassExtraction ALTCoordinateRetainedMass ALTCoordinateReconstructionTransfer
open ALTCompletedClassExpectation ALTCompletedRankData ALTClassCoverage ALTActualClassComparison
open ALTFiniteExpandingPartition ALTActualHighEquivalence ALTActualKeptClasses ALTKeptProjection
open ALTAssemblyRankLoss ALTClassProjectionFrame ALTContractionLift
open ALTActualBadBlockDeletion ALTCoordinateModelChoice PrecisionCoordinateReconstruction
open scoped Matrix.Norms.Frobenius ComplexOrder

set_option maxHeartbeats 2800000 in
-- Combine the varying finite class frames with both expectation summands.
theorem finite_comparison : FiniteComparison := by
  intro d k _ _ _ _ _ U gap edit D N ρ deleted hgap hρ hSmall hσ hLoss hClean
  classical
  let R := classSetoid U gap edit D N ρ deleted hgap hρ.le hSmall hσ hClean
  let _ : Fintype (Class R) := classFintype R
  let _ : DecidableEq (Class R) := Classical.decEq _
  let n := classSize R
  let r := classRank R (weight U gap edit D deleted)
  let loc := physical R (includeBlock U gap edit D deleted)
  have hn (c : Class R) : NeZero (n c) := ⟨(classSize_pos R c).ne'⟩
  have hr (c : Class R) : 0 < r c :=
    classRank_pos R _ (pos_weight U gap edit D deleted) c
  let _ (c : Class R) : NeZero (n c) := hn c
  let _ (c : Class R) : NeZero (r c) := ⟨(hr c).ne'⟩
  obtain ⟨V, hg, hV, hRank, hRes⟩ :=
    actual_classes U gap edit D N ρ deleted hgap hρ.le hSmall hσ hClean
  obtain ⟨A, hA⟩ := exists_canonical_data n r V hg
  let P (a : ALTClassFrames.Slot n) := D.block (loc a)
  let S := ∑ a, P a
  let Q := support n r V
  let F := transition D.units ^ N
  let G := retainedLinear n r V
  have hP (a : ALTClassFrames.Slot n) : IsProj (P a) := D.block_projection _
  have hO (a b : ALTClassFrames.Slot n) (hab : a ≠ b) : P a * P b = 0 :=
    D.block_orthogonal _ _ (fun h => hab (loc.injective h))
  have hSum : S = ∑ i ∈ kept D.block deleted, D.block i := physical_sum U gap edit D deleted R
  have hS : IsProj S := by
    rw [hSum]
    exact retained_isProj D.block deleted D.block_projection D.block_orthogonal
  have hQ : IsProj Q := by
    rw [show Q = frame n r V * (frame n r V)ᴴ from (frame_cogram n r V).symm]
    exact isProj_of_isometry (frame_gram n r V hg)
  have hCover : S * Q = Q := cover_support n r P hP hO V hV
  have hG (X : Matrix d d ℂ) : G (S * X * S) = G X := by
    change retained n r V (S * X * S) = retained n r V X
    rw [← retained_compress_input n r V hg (S * X * S), compress_nested S Q X hS hQ hCover]
    exact retained_compress_input n r V hg X
  have hSame (c) (i j : Fin (n c)) X (hL : P ⟨c, i⟩ * X = X) (hR : X * P ⟨c, j⟩ = X) :
      let W := units n r V c i j
      G X = ((Wᴴ * X).trace / (Wᴴ * W).trace) • W := by
    let a : UIndex n := ⟨c, i, j⟩
    have h := retained_same_rectangle n r V D.block (fun x => (D.block_projection x).1)
      D.block_orthogonal loc loc.injective hV a X hL hR
    rw [← unitAt_trace_gram n r V hg a] at h
    exact h
  have hDiff (a b : ALTClassFrames.Slot n) (hab : a.1 ≠ b.1) X
      (hL : P a * X = X) (hR : X * P b = X) : G X = 0 := by
    apply retained_missing_rectangle n r V D.block (fun x => (D.block_projection x).1)
      D.block_orthogonal loc hV (loc a) (loc b) _ X hL hR
    intro u he
    have h₁ := loc.injective (congrArg Prod.fst he)
    have h₂ := loc.injective (congrArg Prod.snd he)
    exact hab ((congrArg Sigma.fst h₁).trans (congrArg Sigma.fst h₂).symm)
  have hRl (a b : ALTClassFrames.Slot n) :
      High U gap edit D N ρ (loc a) (loc b) ↔ a.1 = b.1 := sameClass_iff R a b
  have hStay (a : ALTClassFrames.Slot n) : loc a ∉ deleted :=
    kept_not_deleted U gap edit D deleted (place R a)
  have hNo (a b : ALTClassFrames.Slot n) :
      ¬ BadEigenvalue U gap edit D N ρ (loc a) (loc b) :=
    fun h => (hClean _ _ h).elim (hStay a) (hStay b)
  have hTr : (1 - S).trace.re / Fintype.card d ≤ 64 * ρ ^ 2 := by
    rw [hSum, retained_trace_loss D.block deleted D.block_projection D.block_sum]
    exact hLoss
  have hTrim : (S - Q).trace.re ≤ (3 * ρ) * S.trace.re := by
    have hh := rank_loss n r V hg (fun c j => P ⟨c, j⟩) (3 * ρ) (fun c j => by
      rw [ALTDiagonalPowerDecay.trace_rank_of_proj _ (hP _), Complex.natCast_re]
      linarith only [hRank c j])
    simpa only [S, Q, Fintype.sum_sigma] using hh
  have hl (a b : ALTClassFrames.Slot n) (X : Matrix d d ℂ) (hL : P a * X = X)
      (hR : X * P b = X) := local_error U gap edit D n r N ρ hρ.le hSmall hgap hσ loc
    loc.injective V hg hr (fun a => kept_nonzero U gap edit D deleted (place R a))
    hV hRank hRl hNo hRes G hSame hDiff a b X hL hR
  refine ⟨A, fun X hX => ?_⟩
  have h := ALTAssemblyUniformRate.finite_compare P hP hO Q hQ hS F G ρ hρ.le
    (ALTSmoothingBounds.power_norm_le D.units N) hG hl hTr hTrim X hX (opposite_contraction X hX)
  have hEA : expectation A X = G X + (1 - Q) * X * (1 - Q) := hA X
  rw [hEA]
  exact h

theorem coordinate_reconstruction : CoordinateReconstruction :=
  coordinate_of_finite finite_comparison

end Papers.LowTotalDegree.BCSHalting.ALTFiniteReconstruction
