import ComplexBinarySpanAngle

/-! The angle theorem directly with the manuscript's
SLₙ(F₂)-homomorphism hypothesis. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.AbstractBinarySpanAngle

open Papers.LowTotalDegree.BCSHalting
open Matrix BinaryAdaptedCoordinates BinaryLinearElementary ElementaryPermutationRoots
open HilbertSubgroupProjection RootSystem
open scoped MatrixGroups

variable {I A G : Type} [Fintype I] [DecidableEq I]
variable [Ring A] [Group G] [RootSystem I A G]

/-- Every binary invertible matrix has determinant one. -/
def unitsToSL : (Matrix I I (ZMod 2))ˣ →* Matrix.SpecialLinearGroup I (ZMod 2) where
  toFun := unitToSL
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem unitsToSL_root (i j : I) (hij : i ≠ j) (a : ZMod 2) :
    unitsToSL (FiniteMatrixSpecialization.transvectionUnit i j hij a) =
      Matrix.SpecialLinearGroup.transvection hij a := by
  apply Subtype.ext
  exact (Matrix.SpecialLinearGroup.transvection_coe hij a).symm

/-- Restrict along the determinant-one parametrization of the binary
general linear group. The permutation hypothesis is the manuscript's
index covariance on all root coefficients. -/
def BinaryLift.ofSL
    (Λ : Matrix.SpecialLinearGroup I (ZMod 2) →* G)
    (hRoot : ∀ (i j : I) (hij : i ≠ j),
      Λ (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 2)) =
        root i j hij (1 : A))
    (hConj : ∀ (σ : Equiv.Perm I) (i j : I) (hij : i ≠ j) (a : A),
      Λ (unitToSL (permUnits (A := ZMod 2) σ)) * root i j hij a *
        (Λ (unitToSL (permUnits (A := ZMod 2) σ)))⁻¹ =
          root (σ i) (σ j) (σ.injective.ne hij) a) :
    BinaryLift (I := I) (A := A) (G := G) where
  hom := Λ.comp unitsToSL
  root_one i j hij := by
    change Λ (unitsToSL (FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2))) = _
    rw [unitsToSL_root, hRoot]
  conj_root := hConj

variable [CharP A 2]

/-- The literal complex operator-norm angle from the manuscript's
binary special linear group homomorphism. -/
theorem arbitrary_projection_angle_complex_ofSL
    (Λ : Matrix.SpecialLinearGroup I (ZMod 2) →* G)
    (hRoot : ∀ (i j : I) (hij : i ≠ j),
      Λ (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 2)) =
        root i j hij (1 : A))
    (hConj : ∀ (σ : Equiv.Perm I) (i j : I) (hij : i ≠ j) (a : A),
      Λ (unitToSL (permUnits (A := ZMod 2) σ)) * root i j hij a *
        (Λ (unitToSL (permUnits (A := ZMod 2) σ)))⁻¹ =
          root (σ i) (σ j) (σ.injective.ne hij) a)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : G →* H ≃ₗᵢ[ℂ] H)
    (V W : Submodule (ZMod 2) (Columns (I := I))) (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2) :
    let B := BinaryLift.ofSL Λ hRoot hConj
    ‖(expectation U (spanStabilizer B V)).comp
      (expectation U (spanStabilizer B W)) - expectation U (spanStabilizer B (V ⊓ W))‖ ≤
        (1/10000 : ℝ) :=
  arbitrary_projection_angle_complex (BinaryLift.ofSL Λ hRoot hConj) U V W hr hV hW

end HaltingLCS.SpectralRoots.AbstractBinarySpanAngle
