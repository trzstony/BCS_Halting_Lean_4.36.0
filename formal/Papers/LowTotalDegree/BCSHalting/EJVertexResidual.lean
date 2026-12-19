module

public import Papers.LowTotalDegree.BCSHalting.EJVertexCodistance
import Mathlib.Tactic

/-! Local graph estimate after projecting away the vertex fixed
space. The two short edges have no component perpendicular to
the central root; exactly the two long edges use the sharp angle. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJVertexResidual

open HilbertSubgroupProjection
open scoped InnerProductSpace

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

theorem four_edge_residual (X Y Z : Subgroup G)
    (hZ : Z ≤ X ⊔ Y)
    (hX : X ≤ Subgroup.normalizer ((Y ⊔ Z : Subgroup G) : Set G))
    (hZX : X ≤ Subgroup.normalizer (Z : Set G))
    (hZY : Y ≤ Subgroup.normalizer (Z : Set G))
    (hAngle : ∀ t ∈ fixed U X, t ∈ (fixed U Z)ᗮ →
      2 * ‖expectation U Y t‖ ^ 2 ≤ ‖t‖ ^ 2)
    (a b c d : H)
    (ha : a ∈ fixed U (X ⊔ Z)) (hb : b ∈ fixed U (Y ⊔ Z))
    (hc : c ∈ fixed U X) (hd : d ∈ fixed U Y) :
    ‖(fixed U (X ⊔ Y))ᗮ.starProjection (a + b + c + d)‖ ^ 2 ≤
      2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) -
      (1 - 1 / Real.sqrt 2) *
        (‖(fixed U Z)ᗮ.starProjection c‖ ^ 2 + ‖(fixed U Z)ᗮ.starProjection d‖ ^ 2) -
      2 * (‖expectation U (X ⊔ Y) a‖ ^ 2 + ‖expectation U (X ⊔ Y) b‖ ^ 2 +
        ‖expectation U (X ⊔ Y) c‖ ^ 2 + ‖expectation U (X ⊔ Y) d‖ ^ 2) := by
  let W := fixed U Z
  let V := fixed U (X ⊔ Y)
  let B : H →L[ℝ] H := W.starProjection - V.starProjection
  let R : H →L[ℝ] H := Wᗮ.starProjection
  have hWV : V ≤ W := fixed_anti U hZ
  have hV1 : V ≤ fixed U (X ⊔ Z) := fixed_anti U (sup_le le_sup_left hZ)
  have hV2 : V ≤ fixed U (Y ⊔ Z) := fixed_anti U (sup_le le_sup_right hZ)
  have hB (t : H) : B t ∈ W :=
    sub_mem (W.starProjection_apply_mem t) (hWV (V.starProjection_apply_mem t))
  have hBV (t : H) : B t ∈ Vᗮ := by
    rw [← V.ker_starProjection, LinearMap.mem_ker]
    have he := congrArg (fun T : H →L[ℝ] H => T t)
      (Submodule.starProjection_comp_starProjection_of_le hWV)
    change V.starProjection (W.starProjection t) = V.starProjection t at he
    change V.starProjection (W.starProjection t - V.starProjection t) = 0
    rw [map_sub, he, Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem t),
      sub_self]
  have hR (t : H) : R t ∈ Wᗮ := Wᗮ.starProjection_apply_mem t
  have hBfix (T : Subgroup G) (hT : T ≤ Subgroup.normalizer (Z : Set G))
      (hVT : V ≤ fixed U T) (t : H) (ht : t ∈ fixed U T) :
      B t ∈ fixed U T ∧ R t ∈ fixed U T := by
    have htW : W.starProjection t ∈ fixed U T := by
      intro x hx
      change U x (expectation U Z t) = expectation U Z t
      rw [expectation_normalizer U _ x (hT hx), ht x hx]
    refine ⟨sub_mem htW (hVT (V.starProjection_apply_mem t)), ?_⟩
    change Wᗮ.starProjection t ∈ fixed U T
    rw [Submodule.starProjection_orthogonal_val]
    exact sub_mem ht htW
  have hBa : B a ∈ fixed U (X ⊔ Z) := by
    refine sub_mem ?_ (hV1 (V.starProjection_apply_mem a))
    have hWa : a ∈ W := fixed_anti U le_sup_right ha
    change W.starProjection a ∈ fixed U (X ⊔ Z)
    rwa [Submodule.starProjection_eq_self_iff.mpr hWa]
  have hBb : B b ∈ fixed U (Y ⊔ Z) := by
    refine sub_mem ?_ (hV2 (V.starProjection_apply_mem b))
    have hWb : b ∈ W := fixed_anti U le_sup_right hb
    change W.starProjection b ∈ fixed U (Y ⊔ Z)
    rwa [Submodule.starProjection_eq_self_iff.mpr hWb]
  have hBc := hBfix X hZX (fixed_anti U le_sup_left) c hc
  have hBd := hBfix Y hZY (fixed_anti U le_sup_right) d hd
  have hRa : R a = 0 := W.starProjection_orthogonal_apply_eq_zero
    (fixed_anti U le_sup_right ha)
  have hRb : R b = 0 := W.starProjection_orthogonal_apply_eq_zero
    (fixed_anti U le_sup_right hb)
  have hFirst := EJVertexCodistance.four_edge_bound U X Y Z hZ hX hZX hZY
    (B a) (B b) (B c) (B d) hBa hBb hBc.1 hBd.1 (hBV a) (hBV c)
  have hSecond := EJVertexCodistance.two_edge_bound U Y (R c) (R d) hBd.2
    (hAngle _ hBc.2 (hR c))
  have hSplit (t : H) : ‖t‖ ^ 2 =
      ‖V.starProjection t‖ ^ 2 + ‖B t‖ ^ 2 + ‖R t‖ ^ 2 := by
    have hp := V.norm_sq_eq_add_norm_sq_starProjection t
    have he : Vᗮ.starProjection t = B t + R t := by
      rw [Submodule.starProjection_orthogonal_val]
      change t - V.starProjection t = W.starProjection t - V.starProjection t + Wᗮ.starProjection t
      rw [Submodule.starProjection_orthogonal_val]
      abel
    rw [he, norm_add_sq_real, (Submodule.mem_orthogonal _ _).1 (hR t) _ (hB t)] at hp
    linarith only [hp]
  have hTotal : Vᗮ.starProjection (a + b + c + d) =
      (B a + B b + B c + B d) + (R c + R d) := by
    rw [Submodule.starProjection_orthogonal_val]
    have he (t : H) : t - V.starProjection t = B t + R t := by
      change t - V.starProjection t = W.starProjection t - V.starProjection t + Wᗮ.starProjection t
      rw [Submodule.starProjection_orthogonal_val]
      abel
    rw [he, map_add, map_add, map_add, map_add, map_add, map_add, hRa, hRb]
    abel
  have hW : B a + B b + B c + B d ∈ W :=
    add_mem (add_mem (add_mem (hB a) (hB b)) (hB c)) (hB d)
  have hWR : R c + R d ∈ Wᗮ := add_mem (hR c) (hR d)
  change ‖Vᗮ.starProjection (a + b + c + d)‖ ^ 2 ≤
    2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) -
      (1 - 1 / Real.sqrt 2) * (‖R c‖ ^ 2 + ‖R d‖ ^ 2) -
      2 * (‖V.starProjection a‖ ^ 2 + ‖V.starProjection b‖ ^ 2 +
        ‖V.starProjection c‖ ^ 2 + ‖V.starProjection d‖ ^ 2)
  rw [hTotal, norm_add_sq_real, (Submodule.mem_orthogonal _ _).1 hWR _ hW]
  have hSa := hSplit a
  have hSb := hSplit b
  rw [hRa, norm_zero, zero_pow (by decide), add_zero] at hSa
  rw [hRb, norm_zero, zero_pow (by decide), add_zero] at hSb
  linarith only [hFirst, hSecond, hSa, hSb, hSplit c, hSplit d]

end Papers.LowTotalDegree.BCSHalting.EJVertexResidual
