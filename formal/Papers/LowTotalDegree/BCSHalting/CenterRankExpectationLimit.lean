module
public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationTransport
public import Papers.LowTotalDegree.BCSHalting.CenterRankClassInternal
public import Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing
public import Papers.LowTotalDegree.BCSHalting.TracialConditionalExpectation
import Mathlib.Tactic

/-! A coordinate expectation onto the internal commutant coincides
with the completed Hilbert projection. Trace orthogonality determines
the projection even though the bounded matrix algebra is not complete. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankExpectationLimit
open Matrix Filter TracialMatrixQuotient TracialDenseBounds TracialHilbertAction
open TracialLimitFunctional TracialConditionalExpectation CenterRankExpectation
open CenterRankClassAlgebra CenterRankClassInternal HilbertFixedProjection
open ALTContractionLift ALTMatrixSmoothing ALTActualGapSmoothing ALTTracialTransition
open ALTProjectedSmoothing ALTDiagonalPowers ALTTracialEnergy
open ALTSignedMatrixFamily ALTLazyOperatorBridge TracialBoundedAlgebra TracialActionGeometry
open TracialQuotientAction
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology ComplexOrder

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (r i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n i j) × Fin (r i j))
  (Σ j : J i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin (dim i)) (Fin (dim i)) ℂ)

abbrev Tests (i : ℕ) := {X : M dim i // Contraction X}

def expTest (X : ∀ i, Tests dim i) : ∀ i, Tests dim i :=
  fun i => ⟨ambient (n i) (r i) (T i) (X i).1, ambient_contraction (n i) (r i) (T i) _ (X i).2⟩

theorem orthogonal (X : ∀ i, Tests dim i) (Y : BSeq dim)
    (hY : ∀ i, Y.val i ∈ rankAlgebra (n i) (r i) (T i)) :
    ⟪dense dim Ω Y, dense dim Ω (boundedLift dim X) -
      dense dim Ω (boundedLift dim (expTest dim n r T X))⟫_ℂ = 0 := by
  change ⟪dense dim Ω Y, denseLinear dim Ω (boundedLift dim X) -
    denseLinear dim Ω (boundedLift dim (expTest dim n r T X))⟫_ℂ = 0
  rw [← (denseLinear dim Ω).map_sub]
  change ⟪coeL2 dim Ω (q dim Ω Y), coeL2 dim Ω
    (q dim Ω (boundedLift dim X - boundedLift dim (expTest dim n r T X)))⟫_ℂ = 0
  rw [inner_coeL2]
  let A := star Y * (boundedLift dim X - boundedLift dim (expTest dim n r T X))
  change seqTrace dim Ω A = 0
  apply tendsto_nhds_unique (tendsto_seqTrace dim Ω A)
  refine tendsto_const_nhds.congr ?_
  intro i
  change 0 = ((Y.val i)ᴴ * ((X i).1 - ambient (n i) (r i) (T i) (X i).1)).trace /
    (dim i : ℂ)
  rw [ambient_orthogonal (n i) (r i) (T i) _ _ (hY i), zero_div]

variable {k : Type} [Fintype k] [Nonempty k]

theorem exists_bounded_projection [NormOneClass (Op dim Ω)]
    (U : k → Units dim) (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hgap : ∀ x, κ * ‖x - familyProjection dim Ω U x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (X : ∀ i, Tests dim i) :
    ∃ B : BSeq dim, dense dim Ω B = familyProjection dim Ω U (dense dim Ω (boundedLift dim X)) := by
  obtain ⟨hPair, hRate⟩ := projections_rate dim Ω U κ hκ.le hκ' hgap
  have hr : 0 ≤ 1 - κ := sub_nonneg.mpr hκ'
  obtain ⟨d, hd, hGood⟩ := exists_powers_depth dim Ω U hΩ (1 - κ) hr hPair
  exact ⟨variablePower dim U d (boundedLift dim X),
    dense_variablePower_eq_projection dim Ω U (familyProjection dim Ω U) _ hr (by linarith)
      hRate d hd hGood X⟩

set_option maxHeartbeats 900000 in
-- Compare the two actual bounded representatives in their trace Hilbert space.
omit [Fintype k] [Nonempty k] in
theorem projection_of_internal
    (U : k → Units dim) (X : ∀ i, Tests dim i)
    (hLift : ∃ B : BSeq dim, dense dim Ω B =
      familyProjection dim Ω U (dense dim Ω (boundedLift dim X)))
    (hModel : ∀ x : RingQuotient dim Ω,
      (∀ g, Commute (q dim Ω (unitaryMatrix dim (U g))) x) ↔
      ∃ Y : BSeq dim, (∀ i, Y.val i ∈ rankAlgebra (n i) (r i) (T i)) ∧ q dim Ω Y = x) :
    dense dim Ω (boundedLift dim (expTest dim n r T X)) =
      familyProjection dim Ω U (dense dim Ω (boundedLift dim X)) := by
  let P := familyProjection dim Ω U
  let F := fixedSubspace (isoFamily dim Ω U)
  let x := dense dim Ω (boundedLift dim X)
  let B := boundedLift dim (expTest dim n r T X)
  let y := dense dim Ω B
  obtain ⟨Z, hZ⟩ := hLift
  have hcomm (Y : BSeq dim) (g : k) :
      completedConj dim Ω (U g) (dense dim Ω Y) = dense dim Ω Y ↔
      Commute (q dim Ω (unitaryMatrix dim (U g))) (q dim Ω Y) := by
    rw [← dense_sequenceConj]
    -- Both bounded sides are equal in L² precisely when they are equal in the algebra.
    change coeL2 dim Ω (q dim Ω (sequenceConj dim (U g) Y)) =
      coeL2 dim Ω (q dim Ω Y) ↔ _
    rw [(coeL2_injective dim Ω).eq_iff]
    change q dim Ω (unitaryMatrix dim (U g) * Y * unitaryMatrix dim (U g)⁻¹) = _ ↔ _
    rw [← exactAction_mk_apply, inner_fixed_iff_commute, embedUnits_mk]
    rfl
  have hB (i : ℕ) : B.val i ∈ rankAlgebra (n i) (r i) (T i) := ambient_mem _ _ _ _
  have hBy (g : k) := (hcomm B g).2 ((hModel _).2 ⟨B, hB, rfl⟩ g)
  have hy : y ∈ F := by
    apply (mem_fixedSubspace_iff _ _).2
    intro g
    cases g with
    | inl g => exact hBy g
    | inr g =>
      change (Unitary.linearIsometryEquiv (unitRep dim Ω (U g)⁻¹)) y = y
      change completedConj dim Ω (U g)⁻¹ y = y
      let V := unitRep dim Ω (U g)
      rw [← unitRep_star_val]
      have hV : (V : Op dim Ω) y = y := hBy g
      calc
        (star V : Op dim Ω) y = (star V : Op dim Ω) ((V : Op dim Ω) y) :=
          congrArg ((star V : Op dim Ω) ·) hV.symm
        _ = ((star V : Op dim Ω) * (V : Op dim Ω)) y := rfl
        _ = y := by rw [Unitary.coe_star_mul_self]; rfl
  have hZc : ∀ g, Commute (q dim Ω (unitaryMatrix dim (U g))) (q dim Ω Z) := by
    intro g
    apply (hcomm Z g).1
    rw [hZ]
    exact projection_fixed dim Ω U x g
  obtain ⟨Y, hY, hYq⟩ := (hModel _).1 hZc
  have hyY : dense dim Ω Y = P x := (congrArg (coeL2 dim Ω) hYq).trans hZ
  have h₁ : ⟪P x, x - y⟫_ℂ = 0 := by
    rw [← hyY]
    exact orthogonal dim Ω n r T X Y hY
  have h₂ : ⟪y, x - y⟫_ℂ = 0 := orthogonal dim Ω n r T X B hB
  have hFix : P x ∈ F := expectation_mem _ _
  have h₃ : ⟪P x - y, x - P x⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp
      (Submodule.starProjection_inner_eq_zero x (P x - y) (F.sub_mem hFix hy))
  have h₄ : ⟪P x - y, x - y⟫_ℂ = 0 := by rw [inner_sub_left, h₁, h₂, sub_self]
  rw [show x - y = (x - P x) + (P x - y) by abel, inner_add_right, h₃, zero_add,
    inner_self_eq_zero] at h₄
  exact (sub_eq_zero.mp h₄).symm

end Papers.LowTotalDegree.BCSHalting.CenterRankExpectationLimit
