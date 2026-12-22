module

public import Papers.LowTotalDegree.BCSHalting.ALTActualCleanRectangle
public import Papers.LowTotalDegree.BCSHalting.ALTActualHighEquivalence
public import Papers.LowTotalDegree.BCSHalting.ALTKeptProjection
import Mathlib.Tactic

/-! The cleaned nonzero physical rectangles yield a genuine finite
equivalence relation; the two normalizations of a high line agree. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualKeptClasses

open Matrix ALTMatrixHilbert ALTMatrixSmoothing ALTActualHighEquivalence ALTKeptProjection
open ALTActualRectangleSpectrum ALTActualBadBlockDeletion ALTFiniteExpandingPartition
open scoped Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ
variable (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
variable (N : ℕ) (ρ : ℝ)
local notation "T" => transition D.units ^ N
local notation "J" => Fin D.kept ⊕ Fin D.discarded

omit [Nonempty d] [Nonempty k] in
theorem has_high_iff (i j : J) (hi : D.block i ≠ 0) :
    HasHighLine U gap edit D N i j ρ ↔ High U gap edit D N ρ i j := by
  constructor
  · rintro ⟨X, hX, hx, lam, hLam, he⟩
    let s : ℝ := Real.sqrt ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ)
    have hir := (ALTAssemblyRankLoss.rank_nonzero_of_proj_ne_zero _ (D.block_projection i) hi).ne
    have hr := (Nat.pos_of_ne_zero hir).trans_le (le_max_left _ (D.block j).rank)
    have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hr)
    let Y : M := ((s : ℂ) • X)
    have hY : ‖Y‖ = s := by
      simp only [Y, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, hx, mul_one]
    refine ⟨Y, norm_pos_iff.mp (hY.symm ▸ hs), ?_, ?_, ?_, lam, hLam, ?_⟩
    · simp only [Y, Matrix.mul_smul, hX.1]
    · simp only [Y, Matrix.smul_mul, hX.2]
    · rw [hY, Real.sq_sqrt (by positivity : (0 : ℝ) ≤
          ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ))]
    · change T Y = (lam : ℂ) • Y
      dsimp only [Y]
      rw [map_smul, he, smul_comm]
  · rintro ⟨X, hx, hL, hR, _, lam, hLam, he⟩
    have hX : X ∈ supported (D.block i) (D.block j) := ⟨hL, hR⟩
    have hEq : T X = (lam : ℂ) • X := he
    refine ⟨ALTMatrixNormalLine.normed X, ALTMatrixNormalLine.normed_supported _ _ _ hX,
      ALTMatrixNormalLine.normed_unit X hx, lam, hLam, ?_⟩
    rw [ALTMatrixNormalLine.normed, map_smul, hEq, smul_comm]

omit [Nonempty d] in
theorem no_high_bound (i j : J) (hi : D.block i ≠ 0) (hρ : 0 ≤ ρ)
    (hClean : i ≠ j → ¬ BadEigenvalue U gap edit D N ρ i j)
    (hNo : ¬ High U gap edit D N ρ i j) :
    ∀ X : M, D.block i * X = X → X * D.block j = X → ‖T X‖ ≤ ρ * ‖X‖ := by
  intro X hL hR
  have hij : i ≠ j := by
    rintro rfl
    exact hNo (high_refl U gap edit D N ρ hρ i hi)
  exact rectangle_low_of_no_high U gap edit D N i j ρ hρ hij (hClean hij)
    (fun h => hNo ((has_high_iff U gap edit D N ρ i j hi).1 h)) X ⟨hL, hR⟩

variable (deleted : Finset (Fin D.kept ⊕ Fin D.discarded))

omit [Nonempty d] [Nonempty k] in
theorem kept_nonzero (i : ↥(kept D.block deleted)) : D.block i.val ≠ 0 := by
  classical
  have h := i.property
  simp only [kept, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.2

omit [Nonempty d] [Nonempty k] in
theorem kept_not_deleted (i : ↥(kept D.block deleted)) : i.val ∉ deleted := by
  classical
  have h := i.property
  simp only [kept, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

theorem high_equivalence (hgap : gap ≤ 1) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 65536)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4)
    (hClean : ∀ i j, BadEigenvalue U gap edit D N ρ i j → i ∈ deleted ∨ j ∈ deleted) :
    Equivalence (fun i j : ↥(kept D.block deleted) => High U gap edit D N ρ i.val j.val) := by
  refine ⟨fun i => high_refl U gap edit D N ρ hρ i.val (kept_nonzero U gap edit D deleted i),
    fun h => high_symm U gap edit D N ρ _ _ h, ?_⟩
  intro i j l hij hjl
  have hne (b : ↥(kept D.block deleted)) := kept_nonzero U gap edit D deleted b
  apply high_trans U gap edit hgap D N ρ hρ hSmall hσ i.val j.val l.val
    (hne i) (hne j) (hne l) _ hij hjl
  apply no_high_bound U gap edit D N ρ i.val l.val (hne i) hρ
  intro _ hBad
  exact (hClean i.val l.val hBad).elim (kept_not_deleted U gap edit D deleted i)
    (kept_not_deleted U gap edit D deleted l)

end Papers.LowTotalDegree.BCSHalting.ALTActualKeptClasses
