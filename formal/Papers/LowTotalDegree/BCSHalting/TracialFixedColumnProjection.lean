module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterMeanCoefficients
public import Papers.LowTotalDegree.BCSHalting.TracialPOneSignRounding
import Mathlib.Tactic

/-! The fixed-column comparison need only be shown on internal real
center contractions. A projected sign is automatically in that
coordinate coefficient box, so the comparison identifies the actual
orthogonal projections on signs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialFixedColumnProjection

open Filter Matrix CenterSignRounding TracialCenterInvariantL2 TracialCenterMeanCoefficients
open TracialHilbertAction TracialDenseAction TracialQuotientAction TracialMatrixQuotient
open HilbertSubgroupProjection TracialBoundedClosure
open TracialPOneSignRounding TracialCenterHamming TracialCenterHammingMetric
open EJPOneProjection EJPrecisionBounds MatrixSOSKazhdanInputs TracialInvariantSignCorrection
open TracialUnitaryQuotient (GroupQuotient)

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable {G : Type} [Group G] (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)

theorem projected_sign_eq_of_internal_transfer
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hPres : PreservesSigns dim Ω Z φ)
    (H P : Subgroup G) (hHP : H ≤ P)
    (hTransfer : ∀ Y : BSeq dim, BoundBy dim 1 Y → (∀ i, coefficientBox dim Z i (Y.val i)) →
      (∀ g ∈ H, exactAction dim Ω φ g (q dim Ω Y) = q dim Ω Y) →
        ∀ g ∈ P, exactAction dim Ω φ g (q dim Ω Y) = q dim Ω Y)
    (a : Signs dim Ω Z) :
    expectation (tracialIso dim Ω φ) P (signVector dim Ω Z a) =
      expectation (tracialIso dim Ω φ) H (signVector dim Ω Z a) := by
  let U := tracialIso dim Ω φ
  let x := signVector dim Ω Z a
  obtain ⟨Y, hBound, hCoeff, hY⟩ := projected_sign_in_box dim Ω Z φ hΩ hPres H a
  change coeL2 dim Ω (q dim Ω Y) = expectation U H x at hY
  have hs : expectation U H x ∈ fixed U H := ((fixed U H).orthogonalProjectionOnto x).property
  have hfix : ∀ g ∈ H, exactAction dim Ω φ g (q dim Ω Y) = q dim Ω Y := by
    intro g hg
    apply TracialConditionalExpectation.coeL2_injective dim Ω
    calc
      _ = action dim Ω φ g (coeL2 dim Ω (q dim Ω Y)) := (action_coe dim Ω φ g _).symm
      _ = _ := by
        rw [hY]
        exact (mem_fixed U H _).mp hs g hg
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · apply (mem_fixed U P _).mpr
    intro g hg
    rw [← hY]
    change action dim Ω φ g (coeL2 dim Ω (q dim Ω Y)) = _
    exact (action_coe dim Ω φ g _).trans
      (congrArg (coeL2 dim Ω) (hTransfer Y hBound hCoeff hfix g hg))
  · intro y hy
    exact Submodule.starProjection_inner_eq_zero x y (fixed_anti U hHP hy)


set_option maxHeartbeats 1050000 in
-- The finite generator set is the original free-ring column alphabet.
theorem projected_sign_sq_bound_of_POne (n : ℕ) (ψ : CoordGroup n →* G)
    (hPres : PreservesSigns dim Ω Z φ) (a : Signs dim Ω Z) {η : ℝ}
    (hη : ∀ s : POneLetter (n + 1), hamming dim Ω Z
      (conjugateSign dim Ω Z φ hPres (ψ (columnGenerator n s).val) a) a ≤ η)
    (hη₀ : 0 ≤ η) :
    ‖signVector dim Ω Z a - expectation (tracialIso dim Ω φ)
        ((ColumnZero n).map ψ) (signVector dim Ω Z a)‖ ^ 2 ≤
      4 * (pOneFactor n : ℝ) ^ 2 * η := by
  let U := tracialIso dim Ω φ
  let x := signVector dim Ω Z a
  have hNorm (s : POneLetter (n + 1)) :
      ‖(U.comp ψ) (columnGenerator n s).val x - x‖ ≤ 2 * Real.sqrt η := by
    have h := hη s
    have he : (U.comp ψ) (columnGenerator n s).val x =
        signVector dim Ω Z (conjugateSign dim Ω Z φ hPres (ψ (columnGenerator n s).val) a) :=
      signVector_conj dim Ω Z φ (ψ (columnGenerator n s).val) a hPres
    rw [hamming_eq_sq, ← he] at h
    calc
      _ ≤ Real.sqrt (4 * η) :=
        (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
      _ = _ := by
        have hs : Real.sqrt 4 = 2 := by norm_num
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), hs]
  have hRes := column_fixed_distance n (U.comp ψ) x (2 * Real.sqrt η) (by positivity) hNorm
  rw [Submodule.starProjection_orthogonal_val] at hRes
  have hEq : fixed (U.comp ψ) (ColumnZero n) = fixed U ((ColumnZero n).map ψ) := by
    ext y
    rw [mem_fixed, mem_fixed]
    constructor
    · intro h g hg
      obtain ⟨v, hv, rfl⟩ := hg
      exact h v hv
    · intro h v hv
      exact h (ψ v) ⟨v, hv, rfl⟩
  have hProj : expectation (U.comp ψ) (ColumnZero n) x =
      expectation U ((ColumnZero n).map ψ) x := by
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [← hEq]
      exact ((fixed (U.comp ψ) (ColumnZero n)).orthogonalProjectionOnto x).property
    · intro z hz
      exact Submodule.starProjection_inner_eq_zero x z (hEq.symm ▸ hz)
  change ‖x - expectation (U.comp ψ) (ColumnZero n) x‖ ≤ _ at hRes
  rw [hProj] at hRes
  change ‖x - expectation U ((ColumnZero n).map ψ) x‖ ^ 2 ≤ _
  calc
    _ ≤ ((pOneFactor n : ℝ) * (2 * Real.sqrt η)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hRes 2
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hη₀]; ring

end Papers.LowTotalDegree.BCSHalting.TracialFixedColumnProjection
