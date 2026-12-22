import Papers.LowTotalDegree.BCSHalting.FixedSpanAngleAveraging
import Papers.LowTotalDegree.BCSHalting.ProjectionAngleFromCorrelation
import Mathlib.Tactic

/-! The sharp scalar and projection part of §6.3. The hypotheses
identify exactly the geometric facts needed from the transported
column stabilizers and the six-rectangle bound. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open Papers.LowTotalDegree.BCSHalting
open FixedSpanAngleAveraging
open scoped InnerProductSpace

variable {X K L H : Type*} [Fintype X] [Fintype K] [Fintype L]
variable [Fintype (K ↪ X)] [Fintype (L ↪ X)]
variable [Nonempty (K ↪ X)] [Nonempty (L ↪ X)]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equations (2302–2315) of the current source: the norm bound 16k/√m
and disjoint residual orthogonality give exactly 258kl/(m-kl). -/
theorem six_rectangle_tuple_angle
    (v : (K ↪ X) → H) (w : (L ↪ X) → H)
    (hV : ∀ f, ‖v f‖ ≤ 1) (hW : ∀ f, ‖w f‖ ≤ 1)
    (P : Submodule ℝ H) [P.HasOrthogonalProjection]
    (hOrthV : ∀ f g, ¬ overlap f g →
      ⟪v f - P.starProjection (v f), v g - P.starProjection (v g)⟫_ℝ = 0)
    (hOrthW : ∀ f g, ¬ overlap f g →
      ⟪w f - P.starProjection (w f), w g - P.starProjection (w g)⟫_ℝ = 0)
    (hMeanV : ‖P.starProjection (tupleAverage v)‖ ≤
      16 * (Fintype.card K : ℝ) / Real.sqrt (Fintype.card X))
    (hMeanW : ‖P.starProjection (tupleAverage w)‖ ≤
      16 * (Fintype.card L : ℝ) / Real.sqrt (Fintype.card X))
    (hm : 0 < (Fintype.card X : ℝ))
    (hSize : (Fintype.card K : ℝ) * Fintype.card L < Fintype.card X)
    (r : ℝ) (hGood : ∀ f g, ¬ overlap f g → ⟪v f, w g⟫_ℝ = r) :
    |r| ≤ 258 * ((Fintype.card K : ℝ) * Fintype.card L) /
      ((Fintype.card X : ℝ) - (Fintype.card K : ℝ) * Fintype.card L) := by
  have he (x : ℝ) : 2*x / ((1/8 : ℝ) * Real.sqrt (Fintype.card X)) =
      16*x / Real.sqrt (Fintype.card X) := by
    field_simp
    ring
  have hv := tuple_average_sq_bound v hV P hOrthV (1/8) (by norm_num) hm
    (by rwa [he])
  have hw := tuple_average_sq_bound w hW P hOrthW (1/8) (by norm_num) hm
    (by rwa [he])
  have h := angle_of_tuple_averages v w hV hW (1/8) r hm hSize hGood hv hw
  norm_num at h
  exact h

/-- Literal final numerical division at r = 10¹². -/
theorem numeric_six_rectangle_angle (m k l : ℝ) (hm : 10^12-1 ≤ m)
    (hk : k ≤ 2) (hl : 0 ≤ l) (hl' : l ≤ 2) :
    258 * (k*l) / (m-k*l) ≤ (1/10000 : ℝ) := by
  have hkl : k*l ≤ (2 : ℝ)*2 := mul_le_mul hk hl' hl (by norm_num)
  norm_num at hm hkl
  have hpos : 0 < m-k*l := by linarith
  apply (div_le_iff₀ hpos).2
  linarith

/-- Operator-norm endpoint once the tuple geometry for the three
specific invariant subspaces has been furnished. -/
theorem operator_angle_from_tuple_geometry (V W D Q : Submodule ℝ H)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    [D.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (hDV : D ≤ V) (hDW : D ≤ W)
    (hm : 10^12-1 ≤ (Fintype.card X : ℝ))
    (hk : (Fintype.card K : ℝ) ≤ 2) (hl : (Fintype.card L : ℝ) ≤ 2)
    (hTuple : ∀ v ∈ V, v ∈ Dᗮ → ∀ w ∈ W, w ∈ Dᗮ → ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∃ u : (K ↪ X) → H, ∃ y : (L ↪ X) → H,
        (∀ f, ‖u f‖ ≤ 1) ∧ (∀ f, ‖y f‖ ≤ 1) ∧
        (∀ f g, ¬ overlap f g →
          ⟪u f - Q.starProjection (u f), u g - Q.starProjection (u g)⟫_ℝ = 0) ∧
        (∀ f g, ¬ overlap f g →
          ⟪y f - Q.starProjection (y f), y g - Q.starProjection (y g)⟫_ℝ = 0) ∧
        ‖Q.starProjection (tupleAverage u)‖ ≤ 16*(Fintype.card K : ℝ)/Real.sqrt (Fintype.card X) ∧
        ‖Q.starProjection (tupleAverage y)‖ ≤ 16*(Fintype.card L : ℝ)/Real.sqrt (Fintype.card X) ∧
        (∀ f g, ¬ overlap f g → ⟪u f, y g⟫_ℝ = ⟪v, w⟫_ℝ)) :
    ‖V.starProjection.comp W.starProjection - D.starProjection‖ ≤ (1/10000 : ℝ) := by
  apply ProjectionAngleFromCorrelation.projection_angle V W D hDV hDW _ (by norm_num)
  intro v hv hvD w hw hwD hvn hwn
  obtain ⟨u,y,hu,hy,huo,hyo,hup,hyp,hgood⟩ := hTuple v hv hvD w hw hwD hvn hwn
  have hmReal : (999999999999 : ℝ) ≤ Fintype.card X := by
    simpa only [show (10 : ℝ)^12-1 = 999999999999 by norm_num] using hm
  have hpos : 0 < (Fintype.card X : ℝ) := by linarith only [hmReal]
  have hl₀ : (0 : ℝ) ≤ Fintype.card L := Nat.cast_nonneg _
  have hkl : (Fintype.card K : ℝ) * Fintype.card L ≤ (2 : ℝ)*2 :=
    mul_le_mul hk hl hl₀ (by norm_num)
  have hsize : (Fintype.card K : ℝ) * Fintype.card L < Fintype.card X := by
    have hh : (2 : ℝ)*2 < Fintype.card X := by linarith only [hmReal]
    exact hkl.trans_lt hh
  exact (six_rectangle_tuple_angle u y hu hy Q huo hyo hup hyp hpos hsize _ hgood).trans
    (numeric_six_rectangle_angle _ _ _ hm hk hl₀ hl)

end HaltingLCS.SpectralRoots
