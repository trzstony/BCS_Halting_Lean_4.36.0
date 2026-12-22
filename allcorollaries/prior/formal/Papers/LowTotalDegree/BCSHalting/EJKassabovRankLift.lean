module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovPrefixLayers
public import Papers.LowTotalDegree.BCSHalting.EJKassabovMassTransfer
public import Papers.LowTotalDegree.BCSHalting.EJKassabovScalars
public import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
import Mathlib.Tactic

/-! Rank lifting in Kassabov's relative estimate by transporting
the orthogonal first-live-slot layers to disjoint subspaces of
the first-slot residual. This is the Hilbert-space part of the
row and column growth step. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovRankLift

open EJKassabovPrefixLayers EJKassabovMassTransfer EJKassabovScalars HilbertSubgroupProjection
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {n : ℕ} (F : Fin n → Submodule ℝ H) [∀ i, (F i).HasOrthogonalProjection]

theorem rank_lift (r m : ℕ) (hrm : r + m ≤ n) (h0 : 0 < n)
    (T : Fin m → H ≃ₗᵢ[ℝ] H)
    (hFirst : ∀ i, (layer F (r + i.val)).map (T i).toLinearEquiv.toLinearMap ≤ (F ⟨0, h0⟩)ᗮ)
    (hAt : ∀ i, (layer F (r + i.val)).map (T i).toLinearEquiv.toLinearMap ≤
      (F ⟨r + i.val, by omega⟩)ᗮ)
    (hBefore : ∀ i j : Fin m, i < j →
      (layer F (r + j.val)).map (T j).toLinearEquiv.toLinearMap ≤ F ⟨r + i.val, by omega⟩)
    (v : H) (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hBase : ‖(slotPrefix F r)ᗮ.starProjection v‖ ≤ a)
    (hAnchor : ‖(F ⟨0, h0⟩)ᗮ.starProjection v‖ ≤ a)
    (hMove : ∀ i, ‖T i v - v‖ ≤ δ) :
    ‖(slotPrefix F (r + m))ᗮ.starProjection v‖ ≤
      Real.sqrt 2 * a + Real.sqrt m * δ := by
  let P (i : Fin m) := layer F (r + i.val)
  let Q (i : Fin m) := (P i).map (T i).toLinearEquiv.toLinearMap
  let _ (i : Fin m) : (Q i).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.map_linearIsometryEquiv (P i) (T i)
  have hOrth : ∀ i j, i ≠ j → Q i ≤ (Q j)ᗮ := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hAt i).trans (Submodule.orthogonal_le (hBefore i j h))
    · exact (Submodule.orthogonal_gc ℝ H _ _).mp
        ((hAt j).trans (Submodule.orthogonal_le (hBefore j i h)))
  have h := transport_mass P Q ((F ⟨0, h0⟩)ᗮ) T (fun _ => rfl)
    hOrth hFirst v δ hδ hMove
  have hSum : (∑ i : Fin m, ‖(P i).starProjection v‖ ^ 2) =
      ‖(slotPrefix F r).starProjection v‖ ^ 2 - ‖(slotPrefix F (r + m)).starProjection v‖ ^ 2 := by
    change (∑ i : Fin m, ‖(layer F (r + i.val)).starProjection v‖ ^ 2) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖(layer F (r + i)).starProjection v‖ ^ 2)]
    exact layer_energy_telescopes F r m v
  have hBeforeE := (slotPrefix F r).norm_sq_eq_add_norm_sq_starProjection v
  have hAfterE := (slotPrefix F (r + m)).norm_sq_eq_add_norm_sq_starProjection v
  have hEq : ‖(slotPrefix F (r + m))ᗮ.starProjection v‖ ^ 2 =
      ‖(slotPrefix F r)ᗮ.starProjection v‖ ^ 2 + ∑ i : Fin m, ‖(P i).starProjection v‖ ^ 2 := by
    linarith only [hBeforeE, hAfterE, hSum]
  have hR : Real.sqrt (∑ i : Fin m, ‖(P i).starProjection v‖ ^ 2) ≤
      a + Real.sqrt m * δ := by
    simpa only [Fintype.card_fin] using h.trans (add_le_add hAnchor (le_refl _))
  have hNon : 0 ≤ ∑ i : Fin m, ‖(P i).starProjection v‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hIn := first_rank_transfer a (Real.sqrt m * δ)
    (Real.sqrt (∑ i : Fin m, ‖(P i).starProjection v‖ ^ 2)) ha (by positivity)
    (Real.sqrt_nonneg _) hR
  rw [Real.sq_sqrt hNon] at hIn
  have hCmp : ‖(slotPrefix F (r + m))ᗮ.starProjection v‖ ≤
      Real.sqrt (a ^ 2 + ∑ i : Fin m, ‖(P i).starProjection v‖ ^ 2) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity), hEq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hBase 2) (le_refl _)
  exact hCmp.trans hIn


end Papers.LowTotalDegree.BCSHalting.EJKassabovRankLift
