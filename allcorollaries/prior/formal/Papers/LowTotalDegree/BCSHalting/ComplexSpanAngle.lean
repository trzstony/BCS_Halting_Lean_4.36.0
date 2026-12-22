module

public import Papers.LowTotalDegree.BCSHalting.BinarySpanAngle
import Mathlib.Tactic

/-! The arbitrary-span angle transfers without loss from the real
Hilbert argument to the complex Hilbert completion of the tracial
action. Complex and scalar-restricted fixed expectations agree. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ComplexSpanAngle

open Filter CorrectedCodeMatrixAction ElementaryBlockColumns ElementaryTupleFixedGeometry
open HilbertSubgroupProjection ElementaryCoordinateAngle BinarySpanAngle
open scoped InnerProductSpace

variable {G I A H : Type} [Group G] [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A group homomorphism into isometries consists of equivalences,
with inverse provided by the action of each group inverse. -/
def ofGroupIsometries (U : G →* (H →ₗᵢ[ℂ] H)) : G →* H ≃ₗᵢ[ℂ] H where
  toFun g :=
    { (U g).toLinearMap with
      invFun := U g⁻¹
      left_inv := fun x => by
        change U g⁻¹ (U g x) = x
        change (U g⁻¹ * U g) x = x
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := fun x => by
        change U g (U g⁻¹ x) = x
        change (U g * U g⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      norm_map' := (U g).norm_map }
  map_one' := by
    ext x
    change U 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change U (g * h) x = U g (U h x)
    rw [map_mul]
    rfl

local instance realInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- Restrict a complex isometric action to real scalars. -/
def realAction (U : G →* H ≃ₗᵢ[ℂ] H) : G →* H ≃ₗᵢ[ℝ] H where
  toFun g :=
    { (U g).toLinearEquiv.restrictScalars ℝ with norm_map' := (U g).norm_map }
  map_one' := by
    ext x
    change U 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    exact act_mul U g h x

theorem expectation_real_eq_complex (U : G →* H ≃ₗᵢ[ℂ] H) (P : Subgroup G) (x : H) :
    expectation (realAction U) P x = expectation U P x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change ∀ g ∈ P, U g (expectation U P x) = expectation U P x
    exact (mem_fixed U P _).1 ((fixed U P).orthogonalProjectionOnto x).2
  · intro y hy
    change Complex.re ⟪x - (fixed U P).starProjection x, y⟫_ℂ = 0
    have hy' : y ∈ fixed U P := hy
    rw [Submodule.starProjection_inner_eq_zero x y hy']
    rfl

theorem orthogonal_real_eq_complex (U : G →* H ≃ₗᵢ[ℂ] H) (P : Subgroup G) (x : H) :
    x ∈ (fixed (realAction U) P)ᗮ ↔ x ∈ (fixed U P)ᗮ := by
  rw [← (fixed (realAction U) P).ker_starProjection, ← (fixed U P).ker_starProjection]
  change expectation (realAction U) P x = 0 ↔ expectation U P x = 0
  rw [expectation_real_eq_complex]

/-- The paper's exact quantitative angle holds on complex Hilbert
representations under the actual complementary elementary Kazhdan
movement input. -/
theorem arbitrary_complex_projection_angle
    (U : elementary I A →* H ≃ₗᵢ[ℂ] H)
    (V W : Submodule (ZMod 2) (BinaryAdaptedCoordinates.Columns (I := I)))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2)
    (hKaz : ∀ (D : Set I) [Fintype (ElementaryTupleFixedGeometry.Complement D)],
      ∀ x ∈ (fixed U (diagonal D))ᗮ, ∃ g : DiagRoot (A := A) D,
        (1 / 1000 : ℝ) / Real.sqrt (Fintype.card (ElementaryTupleFixedGeometry.Complement D)) *
          ‖x‖ ≤
          ‖U (g.operator D) x - x‖) :
    ‖(expectation U (spanStabilizer V)).comp
      (expectation U (spanStabilizer W)) - expectation U (spanStabilizer (V ⊓ W))‖ ≤ 1 / 10000 := by
  have hR (D : Set I) [Fintype (ElementaryTupleFixedGeometry.Complement D)] :
      KazhdanMovement (realAction U) D (1 / 1000) := by
    intro x hx
    exact hKaz D x ((orthogonal_real_eq_complex U _ x).1 hx)
  have hReal := arbitrary_projection_angle (realAction U) V W hr hV hW hR
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let T := (expectation (realAction U) (spanStabilizer V)).comp
    (expectation (realAction U) (spanStabilizer W)) -
      expectation (realAction U) (spanStabilizer (V ⊓ W))
  have hx := T.le_opNorm x
  change ‖expectation (realAction U) (spanStabilizer V)
      (expectation (realAction U) (spanStabilizer W) x) -
      expectation (realAction U) (spanStabilizer (V ⊓ W)) x‖ ≤ _ at hx
  rw [expectation_real_eq_complex, expectation_real_eq_complex, expectation_real_eq_complex] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right hReal (norm_nonneg x))

end Papers.LowTotalDegree.BCSHalting.ComplexSpanAngle
