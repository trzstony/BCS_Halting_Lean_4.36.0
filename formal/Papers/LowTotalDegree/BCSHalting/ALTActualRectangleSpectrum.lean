module

public import Papers.LowTotalDegree.BCSHalting.ALTMatrixNormalLine
public import Papers.LowTotalDegree.BCSHalting.ALTActualBadBlockDeletion
public import Papers.LowTotalDegree.BCSHalting.ALTSmoothingBounds
public import Papers.LowTotalDegree.BCSHalting.ALTAssemblyRankLoss
import Mathlib.Tactic

/-! The cleaned spectrum is the spectrum of the actual coordinate powers. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualRectangleSpectrum

open Matrix Round ALTMatrixHilbert ALTActualSymmetricPower ALTMatrixSmoothing
open ALTBlockSmoothingProperties ALTFiniteExpandingPartition ALTActualBadBlockDeletion
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ
variable (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
variable (N : ℕ) (i j : Fin D.kept ⊕ Fin D.discarded)

omit [Nonempty d] [Nonempty k] in
theorem power_supported :
    ∀ X ∈ supported (D.block i) (D.block j),
      (transition D.units ^ N) X ∈ supported (D.block i) (D.block j) := by
  rintro X ⟨hx, hy⟩
  exact ⟨by rw [← power_left_reduce D.units _ (D.block_projection i).1
    (fun l => D.reduce l i), hx], by
    rw [← power_right_reduce D.units _ (D.block_projection j).1 (fun l => D.reduce l j), hy]⟩

local notation "R" => rectangle (D.block i) (D.block j)
local notation "T" => transition D.units ^ N
local notation "I" => Fin (Module.finrank ℂ R)

omit [Nonempty d] [Nonempty k] in
theorem actual_eigenbasis :
    ∃ b : OrthonormalBasis I ℂ R, ∃ lam : I → ℝ,
      ∀ a, T (coord.symm (b a).val) = (lam a : ℂ) • coord.symm (b a).val :=
  exists_real_eigenbasis _ _ T (power_supported U gap edit D N i j)
    (fun X Y => (smoothing_trace_symmetric D.units N X Y).symm)

omit [Nonempty d] in
theorem eigenvalue_abs_le_one (X : M) (hX : X ≠ 0) (lam : ℝ)
    (he : T X = (lam : ℂ) • X) : |lam| ≤ 1 := by
  have h := ALTSmoothingBounds.power_norm_le D.units N X
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) (norm_pos_iff.mpr hX)

omit [Nonempty d] [Nonempty k] in
theorem axis_of_cleaned (ρ : ℝ) (hij : i ≠ j)
    (hClean : ¬ BadEigenvalue U gap edit D N ρ i j)
    (X : M) (hX : X ∈ supported (D.block i) (D.block j)) (hu : ‖X‖ = 1)
    (lam : ℝ) (he : T X = (lam : ℂ) • X) : |lam| ≤ ρ ∨ 1 - ρ ≤ lam := by
  by_contra hn
  push Not at hn
  have hne : X ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hu
    norm_num at hu
  have hi : D.block i ≠ 0 := by
    intro h
    exact hne (by simpa only [h, Matrix.zero_mul, eq_comm] using hX.1)
  let a : ℝ := Real.sqrt ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ)
  have hir := (ALTAssemblyRankLoss.rank_nonzero_of_proj_ne_zero _ (D.block_projection i) hi).ne
  have hDim : 0 < max (D.block i).rank (D.block j).rank :=
    (Nat.pos_of_ne_zero hir).trans_le (le_max_left _ _)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hDim)
  let Y : M := (a : ℂ) • X
  have hNorm : ‖Y‖ = a := by
    simp only [Y, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, hu, mul_one]
  have hsquare : ‖Y‖ ^ 2 = ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ) := by
    rw [hNorm, Real.sq_sqrt (by positivity : (0 : ℝ) ≤
      ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ))]
  refine hClean ⟨hij, Y, norm_pos_iff.mp (hNorm.symm ▸ ha), ?_, ?_, hsquare, lam,
    hn.1, by linarith only [hn.2], ?_⟩
  · simp only [Y, Matrix.mul_smul, hX.1]
  · simp only [Y, Matrix.smul_mul, hX.2]
  · change T Y = (lam : ℂ) • Y
    dsimp only [Y]
    rw [map_smul, he, smul_comm]

def HasHighLine (ρ : ℝ) : Prop :=
  ∃ X : M, X ∈ supported (D.block i) (D.block j) ∧ ‖X‖ = 1 ∧
    ∃ lam : ℝ, 1 - ρ ≤ lam ∧ T X = (lam : ℂ) • X

omit [Nonempty d] [Nonempty k] in
theorem rectangle_low_of_no_high (ρ : ℝ) (hρ : 0 ≤ ρ) (hij : i ≠ j)
    (hClean : ¬ BadEigenvalue U gap edit D N ρ i j)
    (hNo : ¬ HasHighLine U gap edit D N i j ρ)
    (X : M) (hX : X ∈ supported (D.block i) (D.block j)) :
    ‖T X‖ ≤ ρ * ‖X‖ := by
  obtain ⟨b, lam, he⟩ := actual_eigenbasis U gap edit D N i j
  apply ALTMatrixRectangleApproximation.bound_low _ _ T
    (power_supported U gap edit D N i j) b lam he ρ hρ _ X hX
  intro a
  have hA : coord.symm (b a).val ∈ supported (D.block i) (D.block j) := (b a).property
  have hNorm := matrix_eigenvector_norm (D.block i) (D.block j) b a
  exact (axis_of_cleaned U gap edit D N i j ρ hij hClean _ hA hNorm _ (he a)).resolve_right
    (fun hHigh => hNo ⟨_, hA, hNorm, _, hHigh, he a⟩)

omit [Nonempty d] in
theorem rectangle_basis_rank_case (ρ : ℝ) (hij : i ≠ j)
    (hClean : ¬ BadEigenvalue U gap edit D N ρ i j) :
    ∃ b : OrthonormalBasis I ℂ R, ∃ lam : I → ℝ,
      (∀ a, T (coord.symm (b a).val) = (lam a : ℂ) • coord.symm (b a).val) ∧
      ∀ a, |lam a| ≤ ρ ∨ 1 - ρ ≤ lam a ∧ lam a ≤ 1 := by
  obtain ⟨b, lam, he⟩ := actual_eigenbasis U gap edit D N i j
  refine ⟨b, lam, he, fun a => ?_⟩
  have hA : coord.symm (b a).val ∈ supported (D.block i) (D.block j) := (b a).property
  have hNorm := matrix_eigenvector_norm (D.block i) (D.block j) b a
  have hNe : coord.symm (b a).val ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hNorm
    norm_num at hNorm
  have hb := axis_of_cleaned U gap edit D N i j ρ hij hClean _ hA hNorm _ (he a)
  exact hb.imp id (fun h => ⟨h, (le_abs_self _).trans
    (eigenvalue_abs_le_one U gap edit D N _ hNe _ (he a))⟩)

end Papers.LowTotalDegree.BCSHalting.ALTActualRectangleSpectrum
