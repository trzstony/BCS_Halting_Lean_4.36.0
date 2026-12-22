import AuxiliaryProjectiveData
import ReducedPermutation
import Papers.LowTotalDegree.BCSHalting.MatrixConjugationRepresentation
import Mathlib.Tactic

/-! The actual 24 unitaries of Halting-LCS §7 and their uniform gap, also
after tensoring by an identity acting on any finite-dimensional factor. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

namespace HaltingLCS.AuxiliaryGap

open Matrix
open HaltingLCS.SpectralRoots
open Papers.LowTotalDegree.BCSHalting
open EffectiveMatrixSOS HilbertSubgroupProjection
open scoped Matrix Matrix.Norms.Frobenius Kronecker

noncomputable section

variable (F : Type) [Field F] [Fintype (Points F)]

abbrev AuxIndex := Fin (Module.finrank ℂ (Reduced (Points F)))

def reducedProjectiveRep : SL3 F →* (Reduced (Points F) ≃ₗᵢ[ℂ] Reduced (Points F)) :=
  reducedRep.comp (projectivePerm F)

def reducedBasisGeneric (J : Type) [Fintype J] :
    OrthonormalBasis (Fin (Module.finrank ℂ (Reduced J))) ℂ (Reduced J) :=
  stdOrthonormalBasis ℂ (Reduced J)

def reducedBasis : OrthonormalBasis (AuxIndex F) ℂ (Reduced (Points F)) :=
  reducedBasisGeneric (Points F)

def isometryUnitaryRep {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] [Fintype K] [DecidableEq K] (b : OrthonormalBasis K ℂ H)
    (π : G →* (H ≃ₗᵢ[ℂ] H)) : G →* unitary (Matrix K K ℂ) where
  toFun g := ⟨(π g).toMatrix b.toBasis b.toBasis, (π g).toMatrix_mem_unitaryGroup b b⟩
  map_one' := by
    apply Subtype.ext
    change (π 1).toMatrix b.toBasis b.toBasis = 1
    rw [map_one]
    exact LinearMap.toMatrix_id _
  map_mul' g h := by
    apply Subtype.ext
    change (π (g*h)).toMatrix b.toBasis b.toBasis =
      (π g).toMatrix b.toBasis b.toBasis * (π h).toMatrix b.toBasis b.toBasis
    rw [map_mul]
    exact LinearMap.toMatrix_mul _ _ _

def reducedMatrixRep : SL3 F →* unitary (Matrix (AuxIndex F) (AuxIndex F) ℂ) :=
  isometryUnitaryRep (reducedBasis F) (reducedProjectiveRep F)

theorem points_pair [Finite F] : ∃ i j : Points F, i ≠ j := by
  have h := points_card F
  rw [Nat.card_eq_fintype_card] at h
  have hp : 0 < Nat.card F := Nat.card_pos
  have hP : 1 < Fintype.card (Points F) := by omega
  exact Fintype.one_lt_card_iff.mp hP

theorem aux_index_card [Finite F] :
    Fintype.card (AuxIndex F) = Nat.card F ^ 2 + Nat.card F := by
  classical
  obtain ⟨i, _, _⟩ := points_pair F
  let _ : Nonempty (Points F) := ⟨i⟩
  rw [Fintype.card_fin, reduced_dim, ← Nat.card_eq_fintype_card, points_card, Nat.add_sub_cancel]

theorem reduced_matrix_commutant [Finite F]
    (Y : Matrix (AuxIndex F) (AuxIndex F) ℂ)
    (h : ∀ g, Y * (reducedMatrixRep F g : Matrix _ _ ℂ) = (reducedMatrixRep F g : Matrix _ _ ℂ) * Y) :
    ∃ c : ℂ, Y = c • (1 : Matrix _ _ ℂ) := by
  classical
  obtain ⟨i,j,hij⟩ := points_pair F
  let b := (reducedBasis F).toBasis
  let L := Matrix.toLin b b Y
  have hL (g : SL3 F) (x : Reduced (Points F)) :
      L (reducedIso (projectivePerm F g) x) = reducedIso (projectivePerm F g) (L x) := by
    let Ug := (reducedProjectiveRep F g).toLinearEquiv.toLinearMap
    change L.comp Ug x = Ug.comp L x
    congr 1
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b]
    change LinearMap.toMatrix b b (Matrix.toLin b b Y) * _ =
      _ * LinearMap.toMatrix b b (Matrix.toLin b b Y)
    rw [LinearMap.toMatrix_toLin]
    exact h g
  obtain ⟨c,hc⟩ := reduced_commutant_scalar (projectivePerm F) i j hij
    (projective_two_transitive F) L hL
  have he := congrArg (LinearMap.toMatrix b b) hc
  refine ⟨c, ?_⟩
  simpa [L, LinearMap.toMatrix_id] using he

variable (I : Type) [Fintype I] [DecidableEq I]
abbrev AuxMatrix := Matrix (I × AuxIndex F) (I × AuxIndex F) ℂ

def ampUnitaryHom {K : Type} [Fintype K] [DecidableEq K] :
    unitary (Matrix K K ℂ) →* unitary (Matrix (I × K) (I × K) ℂ) where
  toFun A := ⟨(1 : Matrix I I ℂ) ⊗ₖ (A : Matrix K K ℂ),
    Matrix.kronecker_mem_unitary (one_mem _) A.property⟩
  map_one' := Subtype.ext (show (1 : Matrix I I ℂ) ⊗ₖ (1 : Matrix K K ℂ) = 1 from one_kronecker_one)
  map_mul' A B := Subtype.ext (by
    change (1 : Matrix I I ℂ) ⊗ₖ ((A : Matrix K K ℂ) * (B : Matrix K K ℂ)) =
      ((1 : Matrix I I ℂ) ⊗ₖ (A : Matrix K K ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ (B : Matrix K K ℂ))
    simpa only [Matrix.one_mul] using
      (mul_kronecker_mul (1 : Matrix I I ℂ) (1 : Matrix I I ℂ)
        (A : Matrix K K ℂ) (B : Matrix K K ℂ)))

def amplifiedMatrixRep : SL3 F →* unitary (AuxMatrix F I) :=
  (ampUnitaryHom I).comp (reducedMatrixRep F)

def amplifiedAction {G K : Type} [Group G] [Fintype K] [DecidableEq K]
    (ρ : G →* unitary (Matrix K K ℂ)) : G →* (HS (I × K) ≃ₗᵢ[ℂ] HS (I × K)) :=
  MatrixConjugationRepresentation.rep.comp ((ampUnitaryHom I).comp ρ)

def amplifiedConjugation : SL3 F →* (HS (I × AuxIndex F) ≃ₗᵢ[ℂ] HS (I × AuxIndex F)) :=
  amplifiedAction I (reducedMatrixRep F)

section Blocks

variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix (I × K) (I × K) ℂ

def block (X : M) (i j : I) : Matrix K K ℂ := fun a b => X (i,a) (j,b)

theorem block_mul_kronecker_right (X : M) (Y : Matrix K K ℂ)
    (i j : I) : block I (X * ((1 : Matrix I I ℂ) ⊗ₖ Y)) i j = block I X i j * Y := by
  ext a b
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite, Finset.sum_ite_eq']

theorem block_mul_kronecker_left (X : M) (Y : Matrix K K ℂ)
    (i j : I) : block I (((1 : Matrix I I ℂ) ⊗ₖ Y) * X) i j = Y * block I X i j := by
  ext a b
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

theorem amplified_fixed_iff {G : Type} [Group G] (ρ : G →* unitary (Matrix K K ℂ))
    (hscalar : ∀ Y : Matrix K K ℂ, (∀ g : G, Y * (ρ g : Matrix K K ℂ) = (ρ g : Matrix K K ℂ) * Y) → ∃ c : ℂ, Y = c • 1)
    (X : M) : EffectiveMatrixSOS.vec X ∈ fixed (amplifiedAction I ρ) ⊤ ↔
      ∃ X₀ : Matrix I I ℂ, X = X₀ ⊗ₖ (1 : Matrix K K ℂ) := by
  constructor
  · intro hx
    have hcom (g : G) : X * (ampUnitaryHom I (ρ g) : M) = (ampUnitaryHom I (ρ g) : M) * X := by
      let A : unitary M := ampUnitaryHom I (ρ g)
      have h := hx g (Subgroup.mem_top g)
      change MatrixConjugationRepresentation.action A (EffectiveMatrixSOS.vec X) =
        EffectiveMatrixSOS.vec X at h
      rw [MatrixConjugationRepresentation.action_apply_vec] at h
      have hv : conjugate A X = X := MatrixConjugationRepresentation.vecEquiv.injective h
      have hR : (A : M)ᴴ * (A : M) = 1 := Unitary.coe_star_mul_self A
      have he := congrArg (fun Z : M => Z * (A : M)) hv
      simpa only [conjugate, mul_assoc, hR, mul_one] using he.symm
    have hBlocks (i j : I) : ∃ c : ℂ, block I X i j = c • (1 : Matrix K K ℂ) := by
      apply hscalar
      intro g
      have h := congrArg (fun Z => block I Z i j) (hcom g)
      change block I (X * ((1 : Matrix I I ℂ) ⊗ₖ (ρ g : Matrix K K ℂ))) i j =
        block I (((1 : Matrix I I ℂ) ⊗ₖ (ρ g : Matrix K K ℂ)) * X) i j at h
      rwa [block_mul_kronecker_right, block_mul_kronecker_left] at h
    choose c hc using hBlocks
    refine ⟨Matrix.of c, ?_⟩
    ext ⟨i,a⟩ ⟨j,b⟩
    exact congrFun (congrFun (hc i j) a) b
  · rintro ⟨X₀, rfl⟩ g _
    let A : unitary M := ampUnitaryHom I (ρ g)
    change MatrixConjugationRepresentation.action A (EffectiveMatrixSOS.vec _) =
      EffectiveMatrixSOS.vec _
    rw [MatrixConjugationRepresentation.action_apply_vec, conjugate]
    apply congrArg EffectiveMatrixSOS.vec
    have hcomm : (A : M) * (X₀ ⊗ₖ (1 : Matrix K K ℂ)) =
        (X₀ ⊗ₖ (1 : Matrix K K ℂ)) * (A : M) := by
      change ((1 : Matrix I I ℂ) ⊗ₖ (ρ g : Matrix K K ℂ)) * (X₀ ⊗ₖ (1 : Matrix K K ℂ)) =
        (X₀ ⊗ₖ (1 : Matrix K K ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ (ρ g : Matrix K K ℂ))
      simp only [← mul_kronecker_mul, one_mul, mul_one]
    have hA : (A : M) * (A : M)ᴴ = 1 := Unitary.coe_mul_star_self A
    rw [hcomm, mul_assoc, hA, mul_one]

end Blocks

theorem fixed_is_amplification [Finite F] (X : AuxMatrix F I) :
    EffectiveMatrixSOS.vec X ∈ fixed (amplifiedConjugation F I) ⊤ ↔
      ∃ X₀ : Matrix I I ℂ, X = X₀ ⊗ₖ (1 : Matrix (AuxIndex F) (AuxIndex F) ℂ) :=
  amplified_fixed_iff I (reducedMatrixRep F) (reduced_matrix_commutant F) X

theorem frobenius_action_displacement {K : Type} [Fintype K] [DecidableEq K]
    (A : unitary (Matrix K K ℂ)) (X : Matrix K K ℂ) :
    ‖MatrixConjugationRepresentation.action A (EffectiveMatrixSOS.vec X) - EffectiveMatrixSOS.vec X‖ =
      ‖(A : Matrix K K ℂ) * X - X * (A : Matrix K K ℂ)‖ := by
  rw [MatrixConjugationRepresentation.action_apply_vec, ← map_sub, norm_vec]
  have hR : (A : Matrix K K ℂ) * (A : Matrix K K ℂ)ᴴ = 1 := Unitary.coe_mul_star_self A
  have he : conjugate A X - X =
      ((A : Matrix K K ℂ) * X - X * (A : Matrix K K ℂ)) * (A : Matrix K K ℂ)ᴴ := by
    simp only [conjugate, Matrix.sub_mul, mul_assoc, hR, Matrix.mul_one]
  rw [he]
  exact SlofstraSixRows.frobenius_mul_unitary (star A) _

variable [Algebra (ZMod 2) F] [CharP F 2]

def auxiliaryUnitary (γ : F) (s : Seed) : unitary (AuxMatrix F I) :=
  amplifiedMatrixRep F I (generator γ s)

theorem auxiliary_projection_frobenius_gap (γ : F)
    (hγ : Algebra.adjoin (ZMod 2) ({γ} : Set F) = ⊤)
    (X : AuxMatrix F I) (ε : ℝ) (hε : 0 ≤ ε)
    (hMove : ∀ s : Seed, ‖(auxiliaryUnitary F I γ s : AuxMatrix F I) * X -
      X * (auxiliaryUnitary F I γ s : AuxMatrix F I)‖ ≤ ε) :
    ‖(fixed (amplifiedConjugation F I) ⊤)ᗮ.starProjection (EffectiveMatrixSOS.vec X)‖ ≤
      432 * ε := by
  classical
  let U := amplifiedConjugation F I
  let _ : RootSystem (Fin 3) F (SL3 F) := sl3RootSystem
  have hRoot (i j : Fin 3) (hij : i ≠ j) (a : F) (ha : a ∈ binarySpan γ) :
      ‖U (RootSystem.root i j hij a) (EffectiveMatrixSOS.vec X) - EffectiveMatrixSOS.vec X‖ ≤ ε := by
    obtain ⟨s,hs⟩ := every_span_generator γ hij ha
    change ‖U (Matrix.SpecialLinearGroup.transvection hij a) (EffectiveMatrixSOS.vec X) - EffectiveMatrixSOS.vec X‖ ≤ ε
    rw [← hs]
    let A : unitary (AuxMatrix F I) := auxiliaryUnitary F I γ s
    change ‖MatrixConjugationRepresentation.action A (EffectiveMatrixSOS.vec X) - EffectiveMatrixSOS.vec X‖ ≤ ε
    rw [frobenius_action_displacement]
    exact hMove s
  have hGap := (RootUniformGap.abstract_uniform_gap_complex (binarySpan γ) (by decide)
    (binarySpan_one γ) (binarySpan_generates γ hγ) U (EffectiveMatrixSOS.vec X) ε hε hRoot).2
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (144 : ℝ) * 3 = 432 by norm_num] using hGap

end

end HaltingLCS.AuxiliaryGap
