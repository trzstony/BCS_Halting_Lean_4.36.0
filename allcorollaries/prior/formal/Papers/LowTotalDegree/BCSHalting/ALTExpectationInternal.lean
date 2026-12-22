module

public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationActual
public import Papers.LowTotalDegree.BCSHalting.TracialLocalContractionGap
import Mathlib.Tactic

/-! Equality of the bounded coordinate expectation with the completed
fixed-space projection implies exact internality in the tracial algebra. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTExpectationInternal

open Matrix Filter TracialMatrixQuotient TracialDenseBounds TracialHilbertAction
open CenterRankExpectation CenterRankExpectationLimit CenterRankClassAlgebra
open ALTContractionLift ALTActualGapSmoothing ALTTracialTransition
open HilbertFixedProjection TracialBoundedAlgebra TracialActionGeometry
open TracialQuotientAction TracialContractionCoordinates TracialConditionalExpectation
open ALTLazyOperatorBridge ALTDiagonalPowers ALTMatrixSmoothing
open scoped Topology

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (r i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n i j) × Fin (r i j))
  (Σ j : J i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] M dim i)
variable {k : Type} [Fintype k] [Nonempty k]

def lift (A : BSeq dim) : BSeq dim :=
  TracialLocalContractionGap.mapSeq dim (fun i => ambient (n i) (r i) (T i))
    (fun i X => ambient_contraction (n i) (r i) (T i) X) A

theorem lift_val (A : BSeq dim) (i : ℕ) :
    (lift dim n r T A).val i = ambient (n i) (r i) (T i) (A.val i) := rfl

omit [Fintype k] [Nonempty k] in
theorem projection_all (U : k → Units dim)
    (h : ∀ X : ∀ i, Tests dim i, dense dim Ω (boundedLift dim (expTest dim n r T X)) =
      familyProjection dim Ω U (dense dim Ω (boundedLift dim X))) (A : BSeq dim) :
    dense dim Ω (lift dim n r T A) = familyProjection dim Ω U (dense dim Ω A) := by
  obtain ⟨t, ht, hA⟩ := exists_scaled_gram dim A
  let X : ∀ i, Tests dim i := fun i => ⟨(t : ℂ) • A.val i, (hA i).1⟩
  have hX : boundedLift dim X = (t : ℂ) • A := rfl
  have hY : boundedLift dim (expTest dim n r T X) = (t : ℂ) • lift dim n r T A := by
    apply Subtype.ext
    funext i
    change ambient (n i) (r i) (T i) ((t : ℂ) • A.val i) =
      (t : ℂ) • ambient (n i) (r i) (T i) (A.val i)
    rw [map_smul]
  have he := h X
  rw [hY, hX] at he
  change denseLinear dim Ω ((t : ℂ) • lift dim n r T A) =
    familyProjection dim Ω U (denseLinear dim Ω ((t : ℂ) • A)) at he
  simp only [map_smul] at he
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr ht.ne') he

theorem dense_fixed_iff_commute (V : Units dim) (A : BSeq dim) :
    completedConj dim Ω V (dense dim Ω A) = dense dim Ω A ↔
      Commute (q dim Ω (unitaryMatrix dim V)) (q dim Ω A) := by
  rw [← dense_sequenceConj]
  change coeL2 dim Ω (q dim Ω (sequenceConj dim V A)) = coeL2 dim Ω (q dim Ω A) ↔ _
  rw [(coeL2_injective dim Ω).eq_iff]
  change q dim Ω (unitaryMatrix dim V * A * unitaryMatrix dim V⁻¹) = _ ↔ _
  rw [← exactAction_mk_apply, inner_fixed_iff_commute, embedUnits_mk]
  rfl

omit [Fintype k] [Nonempty k] in
theorem projection_fixed_iff_commute (U : k → Units dim) (A : BSeq dim) :
    familyProjection dim Ω U (dense dim Ω A) = dense dim Ω A ↔
      ∀ g, Commute (q dim Ω (unitaryMatrix dim (U g))) (q dim Ω A) := by
  constructor
  · intro h g
    apply (dense_fixed_iff_commute dim Ω (U g) A).1
    rw [← h]
    exact projection_fixed dim Ω U _ g
  · intro h
    change (fixedSubspace (isoFamily dim Ω U)).starProjection (dense dim Ω A) = _
    apply Submodule.starProjection_eq_self_iff.mpr
    apply (mem_fixedSubspace_iff _ _).2
    intro g
    cases g with
    | inl g => exact (dense_fixed_iff_commute dim Ω (U g) A).2 (h g)
    | inr g =>
      change completedConj dim Ω (U g)⁻¹ (dense dim Ω A) = dense dim Ω A
      let V := unitRep dim Ω (U g)
      rw [← unitRep_star_val]
      have hV : (V : ALTLazyOperatorBridge.Op dim Ω) (dense dim Ω A) = dense dim Ω A :=
        (dense_fixed_iff_commute dim Ω (U g) A).2 (h g)
      calc
        _ = (star V : ALTLazyOperatorBridge.Op dim Ω) ((V : ALTLazyOperatorBridge.Op dim Ω)
           (dense dim Ω A)) :=
          congrArg (fun x => (star V : ALTLazyOperatorBridge.Op dim Ω) x) hV.symm
        _ = ((star V : ALTLazyOperatorBridge.Op dim Ω) * (V : ALTLazyOperatorBridge.Op dim Ω))
            (dense dim Ω A) := rfl
        _ = _ := by rw [Unitary.coe_star_mul_self]; rfl

omit [Fintype k] [Nonempty k] in
theorem model_of_projection (U : k → Units dim)
    (h : ∀ X : ∀ i, Tests dim i, dense dim Ω (boundedLift dim (expTest dim n r T X)) =
      familyProjection dim Ω U (dense dim Ω (boundedLift dim X))) :
    CenterRankExpectationActual.Model dim Ω n r T U := by
  intro x
  constructor
  · intro hx
    obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ∀ g, Commute (q dim Ω (unitaryMatrix dim (U g))) (q dim Ω A) at hx
    have he := (projection_all dim Ω n r T U h A).trans
      ((projection_fixed_iff_commute dim Ω U A).2 hx)
    exact ⟨lift dim n r T A, fun i => ambient_mem _ _ _ _, (coeL2_injective dim Ω) he⟩
  · rintro ⟨A, hA, rfl⟩
    have hId : lift dim n r T A = A := by
      apply Subtype.ext
      funext i
      exact ambient_fix _ _ _ _ (hA i)
    have he := projection_all dim Ω n r T U h A
    rw [hId] at he
    exact (projection_fixed_iff_commute dim Ω U A).1 he.symm

set_option maxHeartbeats 600000 in
-- Compare two bounded representatives with different coordinate constructions.
omit [Fintype k] [Nonempty k] in
theorem model_of_power_comparison {l : Type} [Fintype l] [Nonempty l]
    (U : k → Units dim) (V : l → Units dim) (N : ℕ → ℕ) (ε : ℕ → ℝ)
    (hε : Tendsto ε Ω (𝓝 0))
    (hClose : ∀ᶠ i in (↑Ω : Filter ℕ), ∀ X : Tests dim i,
      norm₂ dim i ((transition (fun g => V g i) ^ N i) X.val -
        ambient (n i) (r i) (T i) X.val) ≤ ε i)
    (hPower : ∀ X : ∀ i, Tests dim i, dense dim Ω (variablePower dim V N (boundedLift dim X)) =
      familyProjection dim Ω U (dense dim Ω (boundedLift dim X))) :
    CenterRankExpectationActual.Model dim Ω n r T U := by
  apply model_of_projection dim Ω n r T U
  intro X
  let A := variablePower dim V N (boundedLift dim X)
  let B := boundedLift dim (expTest dim n r T X)
  have he : q dim Ω A = q dim Ω B := by
    apply (q_eq_iff dim Ω _ _).2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
    · exact Filter.Eventually.of_forall fun i => norm₂_nonneg dim i _
    · filter_upwards [hClose] with i hi
      change norm₂ dim i ((transition (fun g => V g i) ^ N i) (X i).val -
        ambient (n i) (r i) (T i) (X i).val) ≤ ε i
      exact hi (X i)
  exact (congrArg (coeL2 dim Ω) he.symm).trans (hPower X)

end Papers.LowTotalDegree.BCSHalting.ALTExpectationInternal
