module
public import Papers.LowTotalDegree.BCSHalting.SmoothingSpectral
import Mathlib.Tactic

/-! The lazy symmetric average of a finite unitary family converts
a Kazhdan displacement into the precise squared spectral-gap input. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.LazyKazhdanGap
open ContinuousLinearMap
open scoped BigOperators InnerProductSpace
variable {S H : Type} [Fintype S] [Nonempty S] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => (H →L[ℂ] H)
local notation "countScale" => ((4 * (Fintype.card S : ℝ))⁻¹)

noncomputable def deficit (U : S → unitary Op) : Op :=
  countScale • ∑ s, star (1 - (U s : Op)) * (1 - (U s : Op))

noncomputable def lazy (U : S → unitary Op) : Op := 1 - deficit U

theorem deficit_psd (U : S → unitary Op) : 0 ≤ deficit U := by
  unfold deficit
  apply smul_nonneg (by positivity)
  exact Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

theorem lazy_psd (U : S → unitary Op) : 0 ≤ lazy U := by
  have hop (s : S) :
      star (1 - (U s : Op)) * (1 - (U s : Op)) +
        star (1 + (U s : Op)) * (1 + (U s : Op)) = (4 : ℝ) • (1 : Op) := by
    simp only [star_sub, star_add, star_one, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one]
    rw [Unitary.coe_star_mul_self, ← Nat.cast_ofNat]
    norm_num
    module
  have hsum :
      deficit U + countScale • (∑ s, star (1 + (U s : Op)) * (1 + (U s : Op))) = 1 := by
    unfold deficit
    rw [← smul_add, ← Finset.sum_add_distrib]
    simp_rw [hop]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    have hh : countScale * ((Fintype.card S : ℝ) * 4) = 1 := by
      have hn : (Fintype.card S : ℝ) ≠ 0 := by positivity
      field_simp
    rw [mul_assoc, hh, one_smul]
  have hpos : 0 ≤ countScale • (∑ s, star (1 + (U s : Op)) * (1 + (U s : Op))) := by
    apply smul_nonneg (by positivity)
    exact Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
  unfold lazy
  rw [← hsum, add_sub_cancel_left]
  exact hpos

theorem lazy_le_one (U : S → unitary Op) : lazy U ≤ 1 :=
  sub_le_self _ (deficit_psd U)

omit [Nonempty S] in
theorem deficit_energy (U : S → unitary Op) (x : H) :
    (deficit U).reApplyInnerSelf x =
      countScale * ∑ s, ‖(U s : Op) x - x‖ ^ 2 := by
  rw [reApplyInnerSelf_apply, deficit, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_real_left, RCLike.smul_re]
  congr 1
  simp only [sum_apply, sum_inner]
  change (∑ s, ⟪(star (1 - (U s : Op)) * (1 - (U s : Op))) x, x⟫_ℂ).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [star_eq_adjoint]
  change RCLike.re ⟪adjoint (1 - (U s : Op)) ((1 - (U s : Op)) x), x⟫_ℂ = _
  rw [adjoint_inner_left, inner_self_eq_norm_sq, sub_apply, norm_sub_rev]
  rfl

omit [Nonempty S] in
theorem displacement_to_gap (U : S → unitary Op) (x y : H) (κ : ℝ)
    (hfixed : ∀ s, (U s : Op) y = y)
    (hκ : 0 ≤ κ) (has : ∃ s, κ * ‖x - y‖ ≤ ‖(U s : Op) (x - y) - (x - y)‖) :
    (κ ^ 2 * countScale) * ‖x - y‖ ^ 2 ≤ (deficit U).reApplyInnerSelf x := by
  obtain ⟨s, hz⟩ := has
  have he : (U s : Op) (x - y) - (x - y) = (U s : Op) x - x := by
    rw [map_sub, hfixed]
    abel
  rw [he] at hz
  have hsq := pow_le_pow_left₀ (mul_nonneg hκ (norm_nonneg _)) hz 2
  rw [deficit_energy]
  have hsum : ‖(U s : Op) x - x‖ ^ 2 ≤ ∑ s, ‖(U s : Op) x - x‖ ^ 2 :=
    Finset.single_le_sum (f := fun u => ‖(U u : Op) x - x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
  have hclaim := mul_le_mul_of_nonneg_left (hsq.trans hsum) (by positivity : 0 ≤ countScale)
  simpa only [mul_pow, mul_left_comm, mul_assoc] using hclaim

end Papers.LowTotalDegree.BCSHalting.LazyKazhdanGap
