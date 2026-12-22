import GrowingEncoderMeans
import AuxiliaryExactH
import ActualMeanLocalControls
import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationActual

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! The exact ALT tuple is used for reconstruction only. These comparisons
restore the original full-coefficient mean for the literal corner
analysis, retaining nonzero mass for the finite auxiliary tuple. -/
namespace HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.CenterWalk
open Matrix Finset Filter
open TracialMatrixQuotient TracialDenseBounds TracialHilbertAction CenterRankExpectation
open ALTMatrixCoarea ALTSignedMatrixFamily ALTLazyOperatorBridge
open scoped BigOperators Matrix.Norms.Frobenius Topology ComplexOrder

noncomputable section
local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)

variable {R : Type} [Fintype R]
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, AddCommGroup (V i)]
variable [∀ i, Module (ZMod 2) (V i)]
variable (base need : ℕ → ℕ) (T : R → RootFamily base (V := V))
local notation "d" => dimensions base need

def actualMixedRoot (i : ℕ) (s : (Seed ⊕ R) × V i) : unitary (M d i) :=
  s.1.elim (fun a => auxiliaryTuple base need a i)
    (fun r => reindexUnit base need i (originalAmplification base need i (T r i s.2).toMul))

def actualSumEnergy (i : ℕ) (X : M d i) :=
  coordinate_auxiliaryEnergy base need i X + ∑ r : R, coordinate_coefficientMean base need (T r) i X

def fixedSumEnergy (i : ℕ) (X : M d i) :=
  coordinate_auxiliaryEnergy base need i X + ∑ r : R, coordinate_encoderEnergy base need (T r) i X

def encoderMeanConstant : ℝ := 9 + (Fintype.card R : ℝ) * (40 * (432 : ℝ)^2)

theorem encoder_mean_constant_nonneg : 0 ≤ encoderMeanConstant (R := R) := by
  unfold encoderMeanConstant
  positivity

theorem actual_mixed_mean (i : ℕ) (X : M d i) :
    meanEnergy (actualMixedRoot base need T i) X =
      actualSumEnergy base need T i X / (Fintype.card (Seed ⊕ R) : ℝ) := by
  rw [meanEnergy]
  have h := Finset.expect_product (Finset.univ : Finset (Seed ⊕ R)) (Finset.univ : Finset (V i))
    (fun z => rootEnergy (actualMixedRoot base need T i z) X)
  rw [Finset.univ_product_univ] at h
  rw [h, Fintype.expect_eq_sum_div_card, Fintype.sum_sum_type]
  congr 1
  simp only [actualMixedRoot, Sum.elim_inl, Sum.elim_inr, Fintype.expect_const,
    actualSumEnergy, coordinate_auxiliaryEnergy, coordinate_coefficientMean,
    coordinateUnitEnergy_eq_rootEnergy]

theorem fixed_tuple_mean (i : ℕ) (X : M d i) :
    energy (fun k => reconstructionTuple base need T k i) X / (d i : ℝ) =
      fixedSumEnergy base need T i X := by
  unfold fixedSumEnergy energy coordinate_auxiliaryEnergy coordinate_encoderEnergy
  rw [Finset.sum_div, Fintype.sum_sum_type]
  simp only [reconstructionTuple, Sum.elim_inl, Sum.elim_inr, coordinateUnitEnergy, norm₂, div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (d i : ℝ))]

theorem fixed_actual_mean_comparison (hCard : ∀ i, Fintype.card (V i) ≤ need i)
    (i : ℕ) (X : M d i) :
    fixedSumEnergy base need T i X ≤ encoderMeanConstant (R := R) * actualSumEnergy base need T i X ∧
    actualSumEnergy base need T i X ≤ encoderMeanConstant (R := R) * fixedSumEnergy base need T i X := by
  let a := coordinate_auxiliaryEnergy base need i X
  let m (r : R) := coordinate_coefficientMean base need (T r) i X
  let e (r : R) := coordinate_encoderEnergy base need (T r) i X
  let c := 40 * (432 : ℝ)^2
  let N := (Fintype.card R : ℝ)
  let k := encoderMeanConstant (R := R)
  have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have hm (r : R) : 0 ≤ m r := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have he (r : R) : 0 ≤ e r := sq_nonneg _
  have h (r : R) := coordinate_encoder_mean_any_matrix base need hCard (T r) i X
  have h₁ : (∑ r, e r) ≤ 8 * (∑ r, m r) + N * (c * a) := by
    have hh := sum_le_sum (fun r (_ : r ∈ (univ : Finset R)) => (h r).1)
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N, m, e, c, a, mul_assoc, mul_comm, mul_left_comm] using hh
  have h₂ : (∑ r, m r) ≤ 8 * (∑ r, e r) + N * (c * a) := by
    have hh := sum_le_sum (fun r (_ : r ∈ (univ : Finset R)) => (h r).2)
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N, m, e, c, a, mul_assoc, mul_comm, mul_left_comm] using hh
  have hkc : 1 + N * c ≤ k := by dsimp [k,N,c,encoderMeanConstant]; linarith
  have hk8 : 8 ≤ k := by
    have hn : 0 ≤ N * c := by dsimp [N,c]; positivity
    dsimp [k,encoderMeanConstant,N,c] at *
    linarith
  change a + ∑ r, e r ≤ k * (a + ∑ r, m r) ∧ a + ∑ r, m r ≤ k * (a + ∑ r, e r)
  constructor
  · have hC := mul_le_mul_of_nonneg_right hkc ha
    have hM := mul_le_mul_of_nonneg_right hk8 (show 0 ≤ ∑ r, m r from sum_nonneg fun r _ => hm r)
    rw [mul_add]
    nlinarith only [h₁,hC,hM]
  · have hC := mul_le_mul_of_nonneg_right hkc ha
    have hM := mul_le_mul_of_nonneg_right hk8 (show 0 ≤ ∑ r, e r from sum_nonneg fun r _ => he r)
    rw [mul_add]
    nlinarith only [h₂,hC,hM]


variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Ω : Ultrafilter ℕ) [hNormOne : NormOneClass (Op (dimensions base need) Ω)]
include hNormOne
variable (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (r i j)]
variable (T₀ : ∀ i, CenterMaskedRankModel.Model (n i) (r i) ≃⋆ₐ[ℂ] M (dimensions base need) i)

set_option maxHeartbeats 1500000 in
/-- The averaged original H and auxiliary letters satisfy (globalC)
with one uniform coefficient and vanishing slacks in both directions. -/
theorem exists_actual_ambient_controls (hCard : ∀ i, Fintype.card (V i) ≤ need i)
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hgap : ∀ x, κ * ‖x - ALTActualGapSmoothing.familyProjection d Ω
      (reconstructionTuple base need T) x‖ ^ 2 ≤
        ALTTracialEnergy.completedEnergy d Ω (reconstructionTuple base need T) x)
    (hM : CenterRankExpectationActual.Model d Ω n r T₀ (reconstructionTuple base need T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ β₂ : ℕ → ℝ, Tendsto β₁ Ω (𝓝 0) ∧ Tendsto β₂ Ω (𝓝 0) ∧
      (∀ i, 0 ≤ β₁ i) ∧ (∀ i, 0 ≤ β₂ i) ∧
      (∀ i X, Contraction X → ‖X - ambient (n i) (r i) (T₀ i) X‖ ^ 2 / d i ≤
        C * meanEnergy (actualMixedRoot base need T i) X + β₁ i) ∧
      ∀ i X, Contraction X → ambient (n i) (r i) (T₀ i) X = X →
        meanEnergy (actualMixedRoot base need T i) X ≤ β₂ i := by
  let c := encoderMeanConstant (R := R)
  let L := (Fintype.card (Seed ⊕ R) : ℝ)
  have hL : 0 < L := by
    positivity
  have hc : 0 ≤ c := encoder_mean_constant_nonneg
  obtain ⟨β,hβ,hβ₀,hnear,hrev⟩ := @CenterRankExpectationActual.exists_ambient_controls
    J _ _ (Seed ⊕ R) _ _ d Ω n r _ T₀ (reconstructionTuple base need T) hNormOne κ hκ hκ' hΩ hgap hM
  let C := (4 * L * κ)⁻¹ * (c * L)
  let β₂ (i : ℕ) := (4 * c) * β i
  refine ⟨C, by dsimp [C]; positivity, β, β₂, hβ,
    by simpa only [β₂,mul_zero] using hβ.const_mul (4 * c),
    hβ₀, fun i => mul_nonneg (by positivity) (hβ₀ i), ?_, ?_⟩
  · intro i X hX
    have he := hnear i X hX
    change _ ≤ (4 * L * κ)⁻¹ * (energy (fun g => reconstructionTuple base need T g i) X / d i) + β i at he
    rw [fixed_tuple_mean] at he
    have hh := (fixed_actual_mean_comparison base need T hCard i X).1
    rw [show actualSumEnergy base need T i X = meanEnergy (actualMixedRoot base need T i) X * L by
      rw [actual_mixed_mean, div_mul_cancel₀ _ hL.ne']] at hh
    exact he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ (4 * L * κ)⁻¹)) (β i)).trans_eq (by dsimp [C,c]; ring))
  · intro i X hX hx
    have he := hrev i X hX hx
    change energy (fun g => reconstructionTuple base need T g i) X / d i ≤ 4 * L * β i at he
    rw [fixed_tuple_mean] at he
    have hh := (fixed_actual_mean_comparison base need T hCard i X).2
    rw [actual_mixed_mean]
    apply (div_le_iff₀ hL).mpr
    exact hh.trans ((mul_le_mul_of_nonneg_left he hc).trans_eq (by dsimp [β₂,c]; ring))

end
end HaltingLCS.ActualSelectedBlock
