module

public import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! Changing finite matrix coordinates preserves the normalized tracial
metric exactly. In particular the no-case may use only Fin-indexed tuples. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialIndexReindex

open Matrix BaseRestrictionGap SlofstraSixRows
open scoped Matrix.Norms.Frobenius

variable {a b K I : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

def starReindex (e : a ≃ b) : Matrix a a ℂ →⋆* Matrix b b ℂ where
  toFun := Matrix.reindexRingEquiv ℂ e
  map_one' := map_one _
  map_mul' := map_mul _
  map_star' _ := rfl

def unitaryReindex (e : a ≃ b) : U a →* U b :=
  (Unitary.map (starReindex e)).toMonoidHom

theorem frobenius_reindex (e : a ≃ b) (A : Matrix a a ℂ) :
    ‖Matrix.reindexRingEquiv ℂ e A‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  apply congrArg (fun x : ℝ => x ^ (1 / 2 : ℝ))
  change (∑ i : b, ∑ j : b, ‖A (e.symm i) (e.symm j)‖ ^ (2 : ℝ)) = _
  calc
    _ = ∑ i : b, ∑ j : a, ‖A (e.symm i) j‖ ^ (2 : ℝ) :=
      Finset.sum_congr rfl (fun i _ => e.symm.sum_comp (fun j : a => ‖A (e.symm i) j‖ ^ (2 : ℝ)))
    _ = _ := e.symm.sum_comp (fun i : a => ∑ j : a, ‖A i j‖ ^ (2 : ℝ))

theorem hsDistance_reindex (e : a ≃ b) (X Y : U a) :
    hsDistance (unitaryReindex e X) (unitaryReindex e Y) = hsDistance X Y := by
  have h := frobenius_reindex e ((X : Matrix a a ℂ) - (Y : Matrix a a ℂ))
  rw [map_sub] at h
  unfold hsDistance
  change ‖Matrix.reindexRingEquiv ℂ e X.val - Matrix.reindexRingEquiv ℂ e Y.val‖ /
      Real.sqrt (Fintype.card b) = ‖X.val - Y.val‖ / Real.sqrt (Fintype.card a)
  rw [h, Fintype.card_congr e]

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem fin_obstruction_transfers (r : K → FreeGroup I) (w : FreeGroup I) (d : ℝ)
    (hFin : ∀ (m : ℕ), 0 < m → ∀ φ : FreeGroup I →* U (Fin m),
      (∀ k, hsDistance (φ (r k)) 1 ≤ d) → hsDistance (φ w) 1 < 1 / 2) :
    ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      (φ : FreeGroup I →* U α), (∀ k, hsDistance (φ (r k)) 1 ≤ d) →
        hsDistance (φ w) 1 < 1 / 2 := by
  intro α _ _ _ φ hφ
  let e := Fintype.equivFin α
  have h (g : FreeGroup I) :
      hsDistance ((unitaryReindex e |>.comp φ) g) 1 = hsDistance (φ g) 1 := by
    change hsDistance (unitaryReindex e (φ g)) 1 = _
    rw [← map_one (unitaryReindex e), hsDistance_reindex]
  rw [← h]
  exact hFin _ Fintype.card_pos _ (fun k => (h (r k)).trans_le (hφ k))

end Papers.LowTotalDegree.BCSHalting.TracialIndexReindex
