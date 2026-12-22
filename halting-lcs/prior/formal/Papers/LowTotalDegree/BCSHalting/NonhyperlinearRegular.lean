module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! The commuting regular actions on complex ℓ² of an arbitrary group.
For a nontrivial central involution, the difference of its delta vector
and the identity delta vector is an exact normalized signed trace vector. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearRegular

open scoped ENNReal InnerProductSpace

abbrev Hilbert (G : Type) := lp (fun _ : G => ℂ) 2

abbrev Op (G : Type) := Hilbert G →L[ℂ] Hilbert G

variable {G : Type}

def pull (e : G ≃ G) (x : Hilbert G) : Hilbert G :=
  ⟨fun g => x (e g), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    (e.summable_iff.2 ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp x)))⟩

@[simp] theorem pull_apply (e : G ≃ G) (x : Hilbert G) (g : G) : pull e x g = x (e g) := rfl

def pullIso (e : G ≃ G) : Hilbert G ≃ₗᵢ[ℂ] Hilbert G where
  toFun := pull e
  invFun := pull e.symm
  left_inv x := lp.ext (funext fun i => congrArg (fun q => x q) (e.apply_symm_apply i))
  right_inv x := lp.ext (funext fun i => congrArg (fun q => x q) (e.symm_apply_apply i))
  map_add' x y := lp.ext (funext fun _ => rfl)
  map_smul' a x := lp.ext (funext fun _ => rfl)
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x]
    congr 1
    exact e.tsum_eq (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal)

def op (e : G ≃ G) : Op G := (pullIso e).toLinearIsometry.toContinuousLinearMap

@[simp] theorem op_apply (e : G ≃ G) (x : Hilbert G) (i : G) : op e x i = x (e i) := rfl

theorem op_adjoint (e : G ≃ G) : star (op e) = op e.symm := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  have h := (pullIso e).adjoint_eq_symm
  exact h

open Classical in
def delta (g : G) : Hilbert G := lp.single 2 g 1

theorem op_delta (e : G ≃ G) (g : G) : op e (delta g) = delta (e.symm g) := by
  classical
  apply lp.ext
  funext i
  by_cases hi : e i = g
  · have h : i = e.symm g := (e.symm_apply_apply i).symm.trans (congrArg e.symm hi)
    subst g
    simp [delta]
  · have h : i ≠ e.symm g := fun h => hi (h ▸ e.apply_symm_apply g)
    change delta g (e i) = delta (e.symm g) i
    rw [delta, delta, lp.single_apply_ne _ _ _ hi, lp.single_apply_ne _ _ _ h]

variable [Group G]

def left (g : G) : Op G := op (Equiv.mulLeft g⁻¹)

def right (g : G) : Op G := op (Equiv.mulRight g)

@[simp] theorem left_apply (g : G) (x : Hilbert G) (i : G) :
    left g x i = x (g⁻¹ * i) := rfl

@[simp] theorem right_apply (g : G) (x : Hilbert G) (i : G) :
    right g x i = x (i * g) := rfl

theorem left_mul (g h : G) : left (g * h) = left g * left h := by
  ext x i
  change x ((g * h)⁻¹ * i) = x (h⁻¹ * (g⁻¹ * i))
  rw [mul_inv_rev, mul_assoc]

theorem right_mul (g h : G) : right (g * h) = right g * right h := by
  ext x i
  change x (i * (g * h)) = x ((i * g) * h)
  rw [mul_assoc]

theorem left_one : left (1 : G) = 1 := by
  ext x i
  simp

theorem right_one : right (1 : G) = 1 := by
  ext x i
  simp

theorem left_right_commute (g h : G) : Commute (left g) (right h) := by
  change left g * right h = right h * left g
  ext x i
  change x ((g⁻¹ * i) * h) = x (g⁻¹ * (i * h))
  rw [mul_assoc]

theorem left_star (g : G) : star (left g) = left g⁻¹ := by
  rw [left, op_adjoint, left]
  congr 1
  ext i
  simp

theorem right_star (g : G) : star (right g) = right g⁻¹ := by
  rw [right, op_adjoint, right]
  congr 1
  ext i
  rfl

theorem left_delta (g h : G) : left g (delta h) = delta (g * h) := by
  rw [left, op_delta]
  simp

theorem right_delta (g h : G) : right g (delta h) = delta (h * g⁻¹) := by
  rw [right, op_delta]
  rfl

def state (j : G) : Hilbert G :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (delta (1 : G) - delta j)

theorem state_norm {j : G} (hj : j ≠ 1) : ‖state j‖ = 1 := by
  classical
  have hn₁ : ‖delta (1 : G)‖ = 1 := by simp [delta]
  have hn₂ : ‖delta j‖ = 1 := by simp [delta]
  have ho : inner ℂ (delta (1 : G)) (delta j) = 0 := by
    rw [delta, lp.inner_single_left, delta, lp.single_apply_ne _ _ _ hj.symm, inner_zero_right]
  have hs : ‖delta (1 : G) - delta j‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ), ho, hn₁, hn₂]
    norm_num
  rw [state, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hs, inv_mul_cancel₀ (by positivity)]

theorem left_state_agrees {j g : G} (hcentral : Commute j g) :
    left g (state j) = right g⁻¹ (state j) := by
  simp only [state, map_smul, map_sub, left_delta, right_delta, inv_inv, mul_one, one_mul]
  rw [hcentral.eq]

theorem left_marked_state {j : G} (hJ : j * j = 1) : left j (state j) = -state j := by
  simp only [state, map_smul, map_sub, left_delta, mul_one, hJ, ← smul_neg, neg_sub]

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearRegular
