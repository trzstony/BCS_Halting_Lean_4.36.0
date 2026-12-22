import AuxiliaryMatrixGap
import Mathlib.Tactic

/-! The normalized energy formulation and the actual growing family in
Halting-LCS §7 Step 1. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.AuxiliaryGap

open Matrix
open Papers.LowTotalDegree.BCSHalting
open EffectiveMatrixSOS HilbertSubgroupProjection
open scoped Matrix Matrix.Norms.Frobenius Kronecker

noncomputable section

variable (F : Type) [Field F] [Fintype (Points F)]
variable (I : Type) [Fintype I] [DecidableEq I]
variable [Algebra (ZMod 2) F] [CharP F 2] [Finite F]

abbrev AuxIdentity : Matrix (AuxIndex F) (AuxIndex F) ℂ := 1

def auxiliaryProjection (X : AuxMatrix F I) : AuxMatrix F I :=
  MatrixConjugationRepresentation.vecEquiv.symm
    ((fixed (amplifiedConjugation F I) ⊤).starProjection (EffectiveMatrixSOS.vec X))

theorem projection_amplification (X : AuxMatrix F I) :
    ∃ X₀ : Matrix I I ℂ, auxiliaryProjection F I X = X₀ ⊗ₖ AuxIdentity F := by
  apply (fixed_is_amplification F I _).mp
  rw [auxiliaryProjection, MatrixConjugationRepresentation.vec_vecEquiv_symm]
  exact (fixed (amplifiedConjugation F I) ⊤).starProjection_apply_mem _

def displacement (γ : F) (s : Seed) (X : AuxMatrix F I) : AuxMatrix F I :=
  (auxiliaryUnitary F I γ s : AuxMatrix F I) * X - X * (auxiliaryUnitary F I γ s : AuxMatrix F I)

/-- The finite coordinate bound in the normalized trace-two norm has
exactly the rank-three constant 432 and is independent of both sizes. -/
theorem normalized_auxiliary_projection_gap (γ : F)
    (hγ : Algebra.adjoin (ZMod 2) ({γ} : Set F) = ⊤) (X : AuxMatrix F I) :
    ‖normalizedVec (X - auxiliaryProjection F I X)‖ ^ 2 ≤
      (432 : ℝ)^2 * ∑ s : Seed, ‖normalizedVec (displacement F I γ s X)‖ ^ 2 := by
  classical
  let e := ∑ s : Seed, ‖displacement F I γ s X‖ ^ 2
  have he : 0 ≤ e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMove (s : Seed) : ‖displacement F I γ s X‖ ≤ Real.sqrt e := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt he]
    exact Finset.single_le_sum (fun t _ => sq_nonneg ‖displacement F I γ t X‖) (Finset.mem_univ s)
  have h := auxiliary_projection_frobenius_gap F I γ hγ X (Real.sqrt e) (Real.sqrt_nonneg _) hMove
  have hf : ‖X - auxiliaryProjection F I X‖ ≤ 432 * Real.sqrt e := by
    rw [← norm_vec, map_sub, auxiliaryProjection, MatrixConjugationRepresentation.vec_vecEquiv_symm,
      ← Submodule.starProjection_orthogonal_val]
    exact h
  have hsq : ‖X - auxiliaryProjection F I X‖ ^ 2 ≤ (432 : ℝ)^2 * e := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hf 2
    rwa [mul_pow, Real.sq_sqrt he] at hh
  simp_rw [norm_normalizedVec, div_pow, ← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg _)

/-- The 24 actual generators have precisely the advertised amplified
commutant, without first assuming commutation with all of SL₃. -/
theorem auxiliary_fixed_iff (γ : F)
    (hγ : Algebra.adjoin (ZMod 2) ({γ} : Set F) = ⊤) (X : AuxMatrix F I) :
    (∀ s : Seed, displacement F I γ s X = 0) ↔
      ∃ X₀ : Matrix I I ℂ, X = X₀ ⊗ₖ AuxIdentity F := by
  constructor
  · intro h
    have hh := auxiliary_projection_frobenius_gap F I γ hγ X 0 (by norm_num)
      (fun s => by change ‖displacement F I γ s X‖ ≤ 0; rw [h s, norm_zero])
    have he : (fixed (amplifiedConjugation F I) ⊤)ᗮ.starProjection (EffectiveMatrixSOS.vec X) = 0 :=
      norm_le_zero_iff.mp (by simpa using hh)
    have hh' : EffectiveMatrixSOS.vec X ∈ fixed (amplifiedConjugation F I) ⊤ := by
      rw [Submodule.starProjection_orthogonal_val] at he
      rw [sub_eq_zero.mp he]
      exact (fixed (amplifiedConjugation F I) ⊤).starProjection_apply_mem _
    exact (fixed_is_amplification F I _).mp hh'
  · rintro ⟨X₀, rfl⟩ s
    unfold displacement auxiliaryUnitary
    apply sub_eq_zero.mpr
    change ((1 : Matrix I I ℂ) ⊗ₖ ↑(reducedMatrixRep F (generator γ s))) *
      (X₀ ⊗ₖ AuxIdentity F) = (X₀ ⊗ₖ AuxIdentity F) *
        ((1 : Matrix I I ℂ) ⊗ₖ ↑(reducedMatrixRep F (generator γ s)))
    unfold AuxIdentity
    simp only [← mul_kronecker_mul, one_mul, mul_one]

section Growing

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable instance auxiliaryPointsFintype (needed n : ℕ) :
    Fintype (Points (AuxiliaryField needed n)) := Fintype.ofFinite _

def growingAuxiliaryGenerator (needed n : ℕ) : AuxiliaryField needed n :=
  Classical.choose (exists_algebra_generator (F := AuxiliaryField needed n))

theorem growingAuxiliaryGenerator_generates (needed n : ℕ) :
    Algebra.adjoin (ZMod 2) ({growingAuxiliaryGenerator needed n} :
      Set (AuxiliaryField needed n)) = ⊤ :=
  Classical.choose_spec (exists_algebra_generator (F := AuxiliaryField needed n))

def growingAuxiliaryUnitary (needed n : ℕ) (s : Seed) :
    unitary (AuxMatrix (AuxiliaryField needed n) I) :=
  auxiliaryUnitary (AuxiliaryField needed n) I (growingAuxiliaryGenerator needed n) s

theorem growing_auxiliary_dimension (needed n : ℕ) :
    Fintype.card (AuxIndex (AuxiliaryField needed n)) =
      (2 ^ (needed + n + 1)) ^ 2 + 2 ^ (needed + n + 1) := by
  rw [aux_index_card, auxiliaryField_card]

theorem growing_auxiliary_has_room (needed n : ℕ) :
    needed + n ≤ Fintype.card (AuxIndex (AuxiliaryField needed n)) := by
  rw [growing_auxiliary_dimension]
  have h : needed + n + 1 < 2 ^ (needed + n + 1) := Nat.lt_two_pow_self
  omega

theorem growing_auxiliary_projection_gap (needed n : ℕ) (X : AuxMatrix (AuxiliaryField needed n) I) :
    let Fₙ := AuxiliaryField needed n
    ‖normalizedVec (X - auxiliaryProjection Fₙ I X)‖ ^ 2 ≤
      (432 : ℝ)^2 * ∑ s : Seed,
        ‖normalizedVec ((growingAuxiliaryUnitary I needed n s : AuxMatrix Fₙ I) * X -
          X * (growingAuxiliaryUnitary I needed n s : AuxMatrix Fₙ I))‖ ^ 2 :=
  normalized_auxiliary_projection_gap (AuxiliaryField needed n) I _
    (growingAuxiliaryGenerator_generates needed n) X

end Growing

end

end HaltingLCS.AuxiliaryGap
