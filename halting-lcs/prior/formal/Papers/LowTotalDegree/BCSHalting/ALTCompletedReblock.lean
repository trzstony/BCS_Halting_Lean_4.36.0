module

public import Papers.LowTotalDegree.BCSHalting.ALTCoordinateQuotient
public import Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing
import Mathlib.Tactic

/-! The actual block-reducing coordinate lifts have exactly the same
completed transition, energy, and spectral gap as the original generators.
Thus the earlier coordinate smoothing diagonalization may be reused for the
new block-reducing tuple itself. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCompletedReblock

open Filter Matrix TracialMatrixQuotient TracialHilbertAction
open ALTTracialTransition ALTTracialEnergy ALTActualGapSmoothing
open ALTFiniteExpandingPartition ALTCoordinateQuotient ALTLazyOperatorBridge
open ALTDiagonalPowers ALTProjectedSmoothing HilbertFixedProjection
open scoped Topology InnerProductSpace

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem group_class_of_ring_class (u v : Units dim)
    (h : q dim Ω (unitaryMatrix dim u) = q dim Ω (unitaryMatrix dim v)) :
    TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim u =
      TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim v := by
  apply (TracialUnitaryQuotient.q_eq_iff (↑Ω : Filter ℕ) dim u v).mpr
  have h' := (q_eq_iff dim Ω _ _).mp h
  simpa only [norm₂, SlofstraSixRows.hsDistance, Fintype.card_fin, unitaryMatrix] using h'

variable {k : Type} [Fintype k] [Nonempty k]
variable (U : k → Units dim) (gap : ℝ) (β : ℕ → ℝ)
variable (D : ∀ i, ExpandingPartition (fun j => U j i) gap (β i))

def reblocked (j : k × Bool) : Units dim := fun i => (D i).units j

omit [Nonempty k] in
theorem reblocked_class (hβ : Tendsto β Ω (𝓝 0)) (j : k × Bool) :
    TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim (reblocked dim U gap β D j) =
    TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim (U j.1) :=
  group_class_of_ring_class dim Ω _ _ (coordinate_unitary_class dim Ω U gap β hβ D j).symm

omit [Nonempty k] in
theorem reblocked_fixed (hβ : Tendsto β Ω (𝓝 0)) :
    fixedSubspace (isoFamily dim Ω (reblocked dim U gap β D)) =
    fixedSubspace (isoFamily dim Ω U) := by
  have hc := reblocked_class dim Ω U gap β D hβ
  have hl (j : k × Bool) :
      isoFamily dim Ω (reblocked dim U gap β D) (.inl j) =
        isoFamily dim Ω U (.inl j.1) := by
    simp only [isoFamily, Sum.elim_inl, unitRep, hc]
  have hr (j : k × Bool) :
      isoFamily dim Ω (reblocked dim U gap β D) (.inr j) =
        isoFamily dim Ω U (.inr j.1) := by
    simp only [isoFamily, Sum.elim_inr, unitRep, map_inv, hc]
  ext x
  simp only [mem_fixedSubspace_iff]
  constructor
  · intro hx j
    cases j with
    | inl j => rw [← hl (j, false)]; exact hx _
    | inr j => rw [← hr (j, false)]; exact hx _
  · intro hx j
    cases j with
    | inl j => rw [hl j]; exact hx _
    | inr j => rw [hr j]; exact hx _

theorem reblocked_energy (hβ : Tendsto β Ω (𝓝 0)) (x : L2 dim Ω) :
    completedEnergy dim Ω (reblocked dim U gap β D) x = completedEnergy dim Ω U x := by
  have hc := reblocked_class dim Ω U gap β D hβ
  unfold completedEnergy completedConj
  simp only [hc, Fintype.sum_prod_type, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum,
    Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  have hk : (Fintype.card k : ℝ) ≠ 0 := by positivity
  field_simp

theorem reblocked_coordinate_powers [NormOneClass (Op dim Ω)]
    (hβ : Tendsto β Ω (𝓝 0)) (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hg : ∀ x ∈ (fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x) :
    ∃ N : ℕ → ℕ, Tendsto N Ω atTop ∧ ∀ X : ∀ i, Test dim i,
      TracialDenseBounds.dense dim Ω
        (variablePower dim (reblocked dim U gap β D) N (ALTContractionLift.boundedLift dim X)) =
        familyProjection dim Ω U
          (TracialDenseBounds.dense dim Ω (ALTContractionLift.boundedLift dim X)) := by
  let V := reblocked dim U gap β D
  have hFixed := reblocked_fixed dim Ω U gap β D hβ
  have hgV (x) (hx : x ∈ (fixedSubspace (isoFamily dim Ω V))ᗮ) :
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω V x := by
    rw [reblocked_energy dim Ω U gap β D hβ]
    apply hg
    rwa [hFixed] at hx
  have hP : familyProjection dim Ω V = familyProjection dim Ω U := by
    ext x
    change (fixedSubspace (isoFamily dim Ω V)).starProjection x =
      expectation (isoFamily dim Ω U) x
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · rw [hFixed]
      exact expectation_mem _ _
    · rw [hFixed]
      exact expectation_residual_orthogonal _ _
  obtain ⟨hPair, hRate⟩ := projections_rate dim Ω V κ hκ.le hκ'
    (whole_gap_of_complement dim Ω V κ hgV)
  obtain ⟨N, hN, hGood⟩ := exists_powers_depth dim Ω V hΩ (1 - κ) (sub_nonneg.mpr hκ') hPair
  refine ⟨N, hN, fun X => ?_⟩
  rw [← hP]
  exact dense_variablePower_eq_projection dim Ω V _ (1 - κ) (sub_nonneg.mpr hκ')
    (by linarith) hRate N hN hGood X

end Papers.LowTotalDegree.BCSHalting.ALTCompletedReblock
