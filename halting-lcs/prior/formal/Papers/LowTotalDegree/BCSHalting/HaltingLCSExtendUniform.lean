module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTraceGerm
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary
import Mathlib.Tactic

/-! Connect the squared normalized full-matrix bounds of Section 4 to the
first tracial extension in Section 5. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendUniform

open Filter Topology SlofstraSixRows BaseRestrictionGap
open HaltingLCSExtendSplits HaltingLCSExtendTraceGerm HaltingLCSCornerBoundary
open scoped commutatorElement Matrix.Norms.Frobenius

variable {ι I : Type} {ω : Filter ι} {dim : ι → ℕ}

theorem tendsto_of_sq_bound {f b : ι → ℝ}
    (hn : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ^ 2 ≤ b n)
    (h : Tendsto b ω (𝓝 0)) : Tendsto f ω (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_zero, Function.comp_def] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs hn
  intro n
  apply (sq_le_sq₀ (hn n) (Real.sqrt_nonneg (b n))).mp
  rw [Real.sq_sqrt ((sq_nonneg _) |>.trans (hb n))]
  exact hb n

/-- The commutator comparison and the ordered product test agree exactly
when the corner is the full space. -/
theorem productDistance_eq {J : Type} [Fintype J] [DecidableEq J] (X Y Z : U J) :
    hsDistance ⁅X, Y⁆ Z = hsDistance (X * Y) (Z * Y * X) := by
  rw [← hsDistance_right (Y * X) ⁅X, Y⁆ Z]
  simp only [commutatorElement_def, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

theorem atCorner_one_eq {J : Type} [Fintype J] [DecidableEq J] (X Y : U J) :
    atCorner (1 : Matrix J J ℂ) ((X : Matrix J J ℂ) - (Y : Matrix J J ℂ))
      ‖(1 : Matrix J J ℂ)‖ = hsDistance X Y := by
  rw [atCorner, Matrix.mul_one, hsDistance, frobenius_eq_sqrt_trace (1 : Matrix J J ℂ),
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Complex.natCast_re]

variable (D E : ι → Type) [∀ n, AddCommGroup (D n)] [∀ n, Module (ZMod 2) (D n)]
  [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]
  (K : Geometry I)

/-- All errors are the squared normalized estimates at finite stages.
No product or commutation law is assumed for the limiting group. -/
def ofUniformSq
    (T : ∀ n, I → I → (E n →+ Additive (U (Fin (dim n)))))
    (includeD : ∀ n, D n →ₗ[ZMod 2] E n)
    (beta : ∀ n, D n →ₗ[ZMod 2] D n →ₗ[ZMod 2] E n)
    (unit : ∀ n, D n)
    (unit_left : ∀ n a, beta n (unit n) a = includeD n a)
    (unit_right : ∀ n a, beta n a (unit n) = includeD n a)
    (εc εm : ι → ℝ) (hc : Tendsto εc ω (𝓝 0)) (hm : Tendsto εm ω (𝓝 0))
    (comm_sq : ∀ n i j k l (a b : E n), K.Allowed i j → K.Allowed k l →
      Compatible i j k l →
      hsDistance ((T n i j a).toMul * (T n k l b).toMul)
        ((T n k l b).toMul * (T n i j a).toMul) ^ 2 ≤ εc n)
    (prod_sq : ∀ n i j k (a b : D n), K.Allowed i j → K.Allowed j k → i ≠ k →
      hsDistance ((T n i j (includeD n a)).toMul * (T n j k (includeD n b)).toMul)
        ((T n i k (beta n a b)).toMul * (T n j k (includeD n b)).toMul *
          (T n i j (includeD n a)).toMul) ^ 2 ≤ εm n) :
    ApproxRoots ω dim D E K where
  T := T
  includeD := includeD
  beta := beta
  unit := unit
  unit_left := unit_left
  unit_right := unit_right
  comm_defect i j k l a b hij hkl hcompat :=
    tendsto_of_sq_bound (fun _ => TracialUnitaryQuotient.distance_nonneg _ _)
      (fun n => comm_sq n i j k l (a n) (b n) hij hkl hcompat) hc
  prod_defect i j k a b hij hjk hik := by
    simp only [productDistance_eq]
    exact tendsto_of_sq_bound (fun _ => TracialUnitaryQuotient.distance_nonneg _ _)
      (fun n => prod_sq n i j k (a n) (b n) hij hjk hik) hm

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendUniform
