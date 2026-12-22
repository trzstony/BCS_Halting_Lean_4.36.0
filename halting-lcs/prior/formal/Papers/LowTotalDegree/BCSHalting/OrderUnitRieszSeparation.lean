module

public import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic

/-! Algebraic separation from an Archimedean cone at an order unit.
When the candidate has nonnegative augmentation and lies outside the
cone, a separator can take the candidate exactly to zero. No norm,
closure assumption, or topological separation is used. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.OrderUnitRieszSeparation

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem separate (C : PointedCone ℝ E) (e b : E) (aug : E →ₗ[ℝ] ℝ)
    (he : e ∈ C) (hae : aug e = 1) (hab : 0 ≤ aug b)
    (hAug : ∀ x ∈ C, 0 ≤ aug x) (hb : b ∉ C)
    (hUnit : ∀ x, ∃ c : ℝ, c • e + x ∈ C) :
    ∃ f : E →ₗ[ℝ] ℝ, f e = 1 ∧ f b = 0 ∧ ∀ x ∈ C, 0 ≤ f x := by
  let m : ℝ × ℝ →ₗ[ℝ] E :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight e + (LinearMap.snd ℝ ℝ ℝ).smulRight b
  have hMinj : Function.Injective m := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).2
    rintro ⟨a, c⟩ h
    change a • e + c • b = 0 at h
    have hAugEq : a + c * aug b = 0 := by
      have h' := congrArg aug h
      simpa [hae, smul_eq_mul] using h'
    by_cases hc : c = 0
    · have ha : a = 0 := by simpa [hc] using hAugEq
      exact Prod.ext ha hc
    · have hSc : c • (b - aug b • e) = 0 := by
        rw [smul_sub, smul_smul, show c * aug b = -a by linarith, neg_smul,
          sub_neg_eq_add, add_comm]
        exact h
      have hb' : b = aug b • e := sub_eq_zero.mp ((smul_eq_zero.mp hSc).resolve_left hc)
      have hmem : aug b • e ∈ C := C.smul_mem hab he
      exact False.elim (hb (hb' ▸ hmem))
  let p := m.range
  let equiv : (ℝ × ℝ) ≃ₗ[ℝ] p := LinearEquiv.ofInjective m hMinj
  let f : E →ₗ.[ℝ] ℝ := ⟨p, (LinearMap.fst ℝ ℝ ℝ).comp equiv.symm.toLinearMap⟩
  have hCoord (a c : ℝ) : (equiv (a, c) : E) = a • e + c • b := rfl
  have hf (a c : ℝ) : f (equiv (a, c)) = a := by
    change (equiv.symm (equiv (a, c))).1 = a
    rw [LinearEquiv.symm_apply_apply]
  have hfNonneg (x : f.domain) (hx : (x : E) ∈ C) : 0 ≤ f x := by
    obtain ⟨⟨a, c⟩, rfl⟩ := equiv.surjective x
    rw [hCoord] at hx
    rw [hf]
    by_contra! ha
    by_cases hc : c ≤ 0
    · have hh := hAug _ hx
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hae, mul_one] at hh
      linarith only [hh, ha, mul_nonpos_of_nonpos_of_nonneg hc hab]
    · have hp : 0 < c := lt_of_not_ge hc
      have hs : c • b ∈ C := by
        have h := C.add_mem hx (C.smul_mem (show 0 ≤ -a by linarith) he)
        change (a • e + c • b) + (-a) • e ∈ C at h
        rwa [neg_smul, add_assoc, add_comm (c • b), ← add_assoc, add_neg_cancel,
          zero_add] at h
      have hb' := C.smul_mem (inv_pos.mpr hp).le hs
      change c⁻¹ • (c • b) ∈ C at hb'
      rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul] at hb'
      exact hb hb'
  have hDense (x : E) : ∃ y : f.domain, (y : E) + x ∈ C := by
    obtain ⟨c, hc⟩ := hUnit x
    refine ⟨equiv (c, 0), ?_⟩
    simpa [hCoord] using hc
  obtain ⟨F, hF, hp⟩ := riesz_extension C f hfNonneg hDense
  refine ⟨F, ?_, ?_, hp⟩
  · have he' : (equiv (1, 0) : E) = e := by simp [hCoord]
    exact (congrArg F he'.symm).trans ((hF (equiv (1, 0))).trans (hf 1 0))
  · have hb' : (equiv (0, 1) : E) = b := by simp [hCoord]
    exact (congrArg F hb'.symm).trans ((hF (equiv (0, 1))).trans (hf 0 1))

end Papers.LowTotalDegree.BCSHalting.OrderUnitRieszSeparation
