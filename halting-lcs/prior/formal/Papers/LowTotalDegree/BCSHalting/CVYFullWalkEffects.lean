module

public import Papers.LowTotalDegree.BCSHalting.CVYFullMatrixWalkEnergy
import Mathlib.Tactic

/-! All matrices in the actual CVY walk, including their common mean,
remain positive contractions at every depth. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullWalkEffects

open Matrix Finset Cslib CVYFullLocalEnergy CVYFullMatrixPoincare
open CVYFullMatrixWalkAverages CVYFullMatrixWalkEnergy
open scoped ComplexOrder

variable {n I K : Type} [Fintype n] [DecidableEq n] [Fintype I] [Nonempty I]
variable [Fintype K] [Nonempty K]
local notation "M" => Matrix n n ℂ

def Effect (X : M) : Prop := X.PosSemidef ∧ (1 - X).PosSemidef

omit [Fintype n] in
theorem one_effect : Effect (1 : M) := by
  refine ⟨Matrix.PosSemidef.one, ?_⟩
  rw [sub_self]
  exact Matrix.PosSemidef.zero

omit [Fintype n] in
theorem mid_effect (X Y : M) (hX : Effect X) (hY : Effect Y) : Effect (mid X Y) := by
  constructor
  · exact (hX.1.add hY.1).smul (by norm_num)
  · have he : 1 - mid X Y = mid (1 - X) (1 - Y) := by unfold mid; module
    rw [he]
    exact (hX.2.add hY.2).smul (by norm_num)

omit [DecidableEq n] in
theorem localMap_pos (V X : M) (hX : X.PosSemidef) : (localMap V X).PosSemidef := by
  have h1 := hX.conjTranspose_mul_mul_same Vᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h1
  rw [localMap_apply]
  exact (h1.add (hX.conjTranspose_mul_mul_same V)).smul
    (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)

theorem localMap_effect (V X : M) (hX : Effect X) (hL : (1 - Vᴴ * V).PosSemidef)
    (hR : (1 - V * Vᴴ).PosSemidef) : Effect (localMap V X) := by
  have hOne : localMap V 1 = mid (V * Vᴴ) (Vᴴ * V) := by
    simp only [localMap_apply, Matrix.mul_one, mid]
    rfl
  have hEq : 1 - localMap V X = localMap V (1 - X) + mid (1 - V * Vᴴ) (1 - Vᴴ * V) := by
    rw [map_sub, hOne]
    unfold mid
    module
  refine ⟨localMap_pos V X hX.1, ?_⟩
  rw [hEq]
  exact (localMap_pos V _ hX.2).add ((hR.add hL).smul (by norm_num))

omit [Fintype n] in
theorem average_effect {A : Type} [Fintype A] [Nonempty A] (X : A → M)
    (hX : ∀ a, Effect (X a)) :
    Effect (((Fintype.card A : ℝ)⁻¹) • ∑ a, X a) := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by positivity
  constructor
  · exact (Matrix.posSemidef_sum _ fun a _ => (hX a).1).smul (by positivity)
  · have he : 1 - ((Fintype.card A : ℝ)⁻¹) • ∑ a, X a =
        ((Fintype.card A : ℝ)⁻¹) • ∑ a, (1 - X a) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hA, one_smul]
    rw [he]
    exact (Matrix.posSemidef_sum _ fun a _ => (hX a).2).smul (by positivity)

omit [Fintype n] in
theorem mean_effect (X : I → M) (hX : ∀ i, Effect (X i)) : Effect (mean X) := by
  rw [mean_eq_sum]
  exact average_effect X hX

omit [Fintype I] [Nonempty I] in
theorem step_effect (R : RotationMap I K) (V X : I → M) (hX : ∀ i, Effect (X i))
    (hL : ∀ i, (1 - (V i)ᴴ * V i).PosSemidef) (hR : ∀ i, (1 - V i * (V i)ᴴ).PosSemidef)
    (i : I) : Effect (step R V X i) := by
  have hW : Effect (walk R X i) := by
    rw [walk_eq_sum]
    exact average_effect (fun k => X (R.neighbor i k)) fun k => hX _
  have hM := localMap_effect (V i) (X i) (hX i) (hL i) (hR i)
  exact mid_effect _ _ (hX i) (mid_effect _ _ hW hM)

def iterate (R : RotationMap I K) (V : I → M) : ℕ → I → M
  | 0 => fun _ => 1
  | j + 1 => step R V (iterate R V j)

omit [Fintype I] [Nonempty I] in
theorem iterate_effect (R : RotationMap I K) (V : I → M)
    (hL : ∀ i, (1 - (V i)ᴴ * V i).PosSemidef) (hR : ∀ i, (1 - V i * (V i)ᴴ).PosSemidef)
    (j : ℕ) (i : I) : Effect (iterate R V j i) := by
  induction j generalizing i with
  | zero => exact one_effect
  | succ j ih => exact step_effect R V (iterate R V j) ih hL hR i

theorem mean_iterate_effect (R : RotationMap I K) (V : I → M)
    (hL : ∀ i, (1 - (V i)ᴴ * V i).PosSemidef) (hR : ∀ i, (1 - V i * (V i)ᴴ).PosSemidef)
    (j : ℕ) : Effect (mean (iterate R V j)) :=
  mean_effect _ (iterate_effect R V hL hR j)

end Papers.LowTotalDegree.BCSHalting.CVYFullWalkEffects
