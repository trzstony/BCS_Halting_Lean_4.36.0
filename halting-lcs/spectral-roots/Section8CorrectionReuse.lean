import ColumnStabilizerFromGap
import Papers.LowTotalDegree.BCSHalting.TracialArbitrarySignCorrection
import Mathlib.Tactic

/-! Direct reuse of the checked tracial rounding and one-step iteration
on the actual Steinberg-root image of the selected corner. The separate
invariant-defect contraction is an input. No elementary-group
factorization of the unitary homomorphism is required. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8CorrectionReuse

open Filter RootSystem AbstractColumnStabilizer ColumnStabilizerMovement
open Papers.LowTotalDegree.BCSHalting
open CenterSignRounding TracialUnitaryQuotient TracialCenterInvariantL2
open TracialCenterHamming TracialCenterHammingMetric TracialInvariantSignCorrection
open TracialArbitrarySignCorrection TracialHilbertAction HilbertSubgroupProjection

set_option maxHeartbeats 3500000

variable {I A G : Type} [Fintype I]
variable [Ring A] [CharP A 2] [Algebra (ZMod 2) A] [Group G] [RootSystem I A G]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)

open Classical in
def columnConstant (D : Set I) : ℝ :=
  Aq (Fintype.card (ColumnStabilizerMovement.Complement D)) +
    (Fintype.card {i // i ∈ D} : ℝ) *
      (Fintype.card (ColumnStabilizerMovement.Complement D) : ℝ) *
        Lq (Fintype.card (ColumnStabilizerMovement.Complement D))

local notation "S" => Signs dim Ω Z
local notation "sv" => signVector dim Ω Z
local notation "U" => tracialIso dim Ω φ
local notation "Dist" => hamming dim Ω Z
local notation "C" => conjugateSign dim Ω Z φ hPres

open Classical in
/-- The exact squared Hilbert residual needed by the old generic
tracial rounding proof, from Hamming bounds only on the actual
generating coefficient span in the indicated outside subgroup. -/
theorem squared_residual_from_root_tests
    (D : Set I) (E : Submodule (ZMod 2) A)
    (hq : 3 ≤ Fintype.card {i // i ∉ D})
    (hOne : (1 : A) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set A) = ⊤)
    (a : S) (η : ℝ) (hη : 0 ≤ η)
    (hTest : ∀ i j : I, ∀ hij : i ≠ j, j ∉ D → ∀ b ∈ E,
      Dist (C (root i j hij b) a) a ≤ η) :
    ‖sv a - expectation U (outside (A := A) D) (sv a)‖ ^ 2 ≤
      4 * columnConstant D ^ 2 * η := by
  have hs : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hMove (i j : I) (hij : i ≠ j) (hj : j ∉ D) (b : A) (hb : b ∈ E) :
      ‖U (root i j hij b) (sv a) - sv a‖ ≤ 2 * Real.sqrt η := by
    have hh := hTest i j hij hj b hb
    rw [hamming_eq_sq] at hh
    have he : U (root i j hij b) (sv a) = sv (C (root i j hij b) a) :=
      signVector_conj dim Ω Z φ _ a hPres
    rw [← he] at hh
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hs)).1
    rw [mul_pow,Real.sq_sqrt hη]
    linarith only [hh]
  have heps : 0 ≤ 2 * Real.sqrt η := by positivity
  have hBound := (coordinate_stabilizer_bounds_complex D E hq hOne hGen U
    (sv a) (2 * Real.sqrt η) heps hMove).2
  have hb : ‖sv a - expectation U (outside (A := A) D) (sv a)‖ ≤
      columnConstant D * (2 * Real.sqrt η) := by
    change ‖sv a - (fixed U (outside (A := A) D)).starProjection (sv a)‖ ≤ _
    simpa only [Submodule.starProjection_orthogonal_val, columnConstant] using hBound
  have hc : 0 ≤ columnConstant D := by unfold columnConstant Lq Aq; positivity
  calc
    _ ≤ (columnConstant D * (2 * Real.sqrt η)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc heps)).2 hb
    _ = _ := by rw [mul_pow, mul_pow (2 : ℝ), Real.sq_sqrt hη]; ring

open Classical in
/-- Compose the previous generic tracial correction theorem with the
new actual-root spectral projection bound. The remaining invariant
one-step contraction is isolated, not assumed to come from a
fixed-three-generator elementary group. -/
theorem arbitrary_sign_from_invariant_step
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (D : Set I) (E : Submodule (ZMod 2) A)
    (hq : 3 ≤ Fintype.card {i // i ∉ D})
    (hOne : (1 : A) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set A) = ⊤)
    (k₁ k₂ k₃ : G)
    (hStep : ∀ a ∈ invariantSigns dim Ω Z φ hPres (outside (A := A) D),
      pairDefect dim Ω Z φ hPres k₁ k₂ k₃ a ≤ 1 / 100 →
      ∃ b ∈ invariantSigns dim Ω Z φ hPres (outside (A := A) D),
        Dist a b ≤ 2 * pairDefect dim Ω Z φ hPres k₁ k₂ k₃ a ∧
        pairDefect dim Ω Z φ hPres k₁ k₂ k₃ b ≤
          SignCorrectionIteration.rate * pairDefect dim Ω Z φ hPres k₁ k₂ k₃ a)
    (a : S) (η : ℝ) (hη : 0 ≤ η)
    (hTest : ∀ i j : I, ∀ hij : i ≠ j, j ∉ D → ∀ b ∈ E,
      Dist (C (root i j hij b) a) a ≤ η) :
    ∃ b ∈ invariantSigns dim Ω Z φ hPres (outside (A := A) D),
      pairDefect dim Ω Z φ hPres k₁ k₂ k₃ b = 0 ∧
      Dist a b ≤ 100 * pairDefect dim Ω Z φ hPres k₁ k₂ k₃ a +
        1204 * columnConstant D ^ 2 * η := by
  let P := outside (A := A) D
  have hSmall (x : S) (hx : x ∈ invariantSigns dim Ω Z φ hPres P)
      (hs : pairDefect dim Ω Z φ hPres k₁ k₂ k₃ x ≤ 1 / 100) :
      ∃ y, y ∈ invariantSigns dim Ω Z φ hPres P ∧
        pairDefect dim Ω Z φ hPres k₁ k₂ k₃ y = 0 ∧
        Dist x y ≤ 3 * pairDefect dim Ω Z φ hPres k₁ k₂ k₃ x :=
    iterate_invariant_sign dim Ω Z φ hPres hΩ hd P k₁ k₂ k₃ hStep x hx hs
  obtain ⟨b,hb,hDefect,hDist⟩ := reduce_arbitrary_correction dim Ω Z hΩ φ hd hPres P
    k₁ k₂ k₃ hSmall a
  refine ⟨b,hb,hDefect,?_⟩
  have hRes := squared_residual_from_root_tests dim Ω Z φ hPres D E hq hOne hGen a η hη hTest
  dsimp only [P] at hDist
  linarith only [hDist,hRes]

end HaltingLCS.SpectralRoots.Section8CorrectionReuse
