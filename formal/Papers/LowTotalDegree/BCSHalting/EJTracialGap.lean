module

public import Papers.LowTotalDegree.BCSHalting.EJPOneProjection
public import Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing
import Mathlib.Tactic

/-! Turn the actual uniform group displacement into the quantitative gap for
the completed lazy conjugation operator used by the commutant and center
steps. The coordinate unitaries can be finite-dimensional approximants. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJTracialGap

open Filter ALTTracialTransition ALTTracialEnergy ALTLazyOperatorBridge ALTActualGapSmoothing
open HilbertSubgroupProjection HilbertFixedProjection TracialHilbertAction
open TracialUnitaryQuotient EJPOneProjection
open scoped BigOperators

variable {G S : Type} [Group G] [Fintype S] [Nonempty S]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

def completedIso (φ : G →* QuotUnits dim Ω) : G →* (L2 dim Ω ≃ₗᵢ[ℂ] L2 dim Ω) :=
  (Unitary.linearIsometryEquiv.toMonoidHom.comp (unitAction dim Ω)).comp φ

def gapCoeff (B : ℝ) : ℝ := 1 / (B ^ 2 * (4 * (Fintype.card S : ℝ)))

theorem gapCoeff_pos {B : ℝ} (hB : 0 < B) : 0 < gapCoeff (S := S) B := by
  unfold gapCoeff
  positivity

theorem gapCoeff_le_one {B : ℝ} (hB : 1 ≤ B) : gapCoeff (S := S) B ≤ 1 := by
  have hc : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hb : 1 ≤ B ^ 2 := one_le_pow₀ hB
  unfold gapCoeff
  apply div_le_one_of_le₀ _ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ 4 * (Fintype.card S : ℝ) by positivity)
  linarith only [h1, hc]

theorem actual_gap (φ : G →* QuotUnits dim Ω) (gen : S → G) (U : S → Units dim)
    (hU : ∀ s, φ (gen s) = q (↑Ω : Filter ℕ) dim (U s)) (B : ℝ) (hB : 0 < B)
    (uniform : ∀ v δ, 0 ≤ δ →
      (∀ s, ‖completedIso dim Ω φ (gen s) v - v‖ ≤ δ) →
      ∀ g, ‖completedIso dim Ω φ g v - v‖ ≤ B * δ) :
    ∀ x ∈ (fixedSubspace (isoFamily dim Ω U))ᗮ,
      gapCoeff (S := S) B * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x := by
  intro x hx
  let V := completedIso dim Ω φ
  have hGen (s : S) (v : L2 dim Ω) :
      V (gen s) v = completedConj dim Ω (U s) v := by
    change (Unitary.linearIsometryEquiv (unitAction dim Ω (φ (gen s)))) v = _
    rw [hU]
    rfl
  have hFixed : fixed V ⊤ ≤ fixedSubspace (isoFamily dim Ω U) := by
    intro v hv
    apply (mem_fixedSubspace_iff _ _).2
    rintro (s | s)
    · change completedConj dim Ω (U s) v = v
      rw [← hGen]
      exact hv _ (Subgroup.mem_top _)
    · change completedConj dim Ω (U s)⁻¹ v = v
      have hf : completedConj dim Ω (U s) v = v := (hGen s v).symm.trans
        (hv _ (Subgroup.mem_top _))
      have hInv : unitRep dim Ω (U s)⁻¹ = (unitRep dim Ω (U s))⁻¹ := by
        unfold unitRep
        rw [map_inv, map_inv]
      rw [← unitRep_val, hInv]
      change (Unitary.linearIsometryEquiv (unitRep dim Ω (U s))).symm v = v
      apply (Unitary.linearIsometryEquiv (unitRep dim Ω (U s))).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hf.symm
  have hx' : x ∈ (fixed V ⊤)ᗮ := Submodule.orthogonal_le hFixed hx
  let E := ∑ s : S, ‖completedConj dim Ω (U s) x - x‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs (s : S) : ‖V (gen s) x - x‖ ≤ Real.sqrt E := by
    rw [hGen]
    exact (Real.le_sqrt (norm_nonneg _) hE).mpr <|
      Finset.single_le_sum (fun t _ => sq_nonneg ‖completedConj dim Ω (U t) x - x‖)
        (Finset.mem_univ s)
  have hp := fixed_distance_of_orbit V ⊤ x (B * Real.sqrt E) (by positivity)
    (fun g _ => uniform x (Real.sqrt E) (Real.sqrt_nonneg E) hs g)
  rw [(fixed V ⊤)ᗮ.starProjection_eq_self_iff.2 hx'] at hp
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [mul_pow, Real.sq_sqrt hE] at hsq
  have hBsq := sq_pos_of_pos hB
  have hc : 0 < 4 * (Fintype.card S : ℝ) := by positivity
  change (1 / (B ^ 2 * (4 * (Fintype.card S : ℝ)))) * ‖x‖ ^ 2 ≤
    E / (4 * (Fintype.card S : ℝ))
  rw [one_div_mul_eq_div, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hBsq).2 (by linarith only [hsq])) hc.le

end Papers.LowTotalDegree.BCSHalting.EJTracialGap
