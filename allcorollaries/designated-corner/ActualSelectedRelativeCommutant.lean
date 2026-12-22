import RootWalkLimit
import Papers.LowTotalDegree.BCSHalting.CenterSelectedLocalCommutant
import Papers.LowTotalDegree.BCSHalting.CenterMaskedInternalRankModel
import Papers.LowTotalDegree.BCSHalting.CenterRankClassComplex
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! Local two-sided estimates for the growing generator family in the
actual selected normalized corner. The uniformization uses the ambient
family; it makes no exact-additivity claim about the polar factors. -/
namespace HaltingLCS.ActualSelectedBlock

open Matrix Filter Finset
open Papers.LowTotalDegree.BCSHalting
open CornerBasisTransfer CornerWordTransport CornerCoordinateMatrix CornerLocalConjugation
open CoordinateCornerUnitary CornerTraceScaling CornerCoefficientTestLift
open CenterSelectedLocalCommutant CornerExpectationCoordinates CenterRankExpectation
open CenterRankClassAlgebra BlockDiagonalGap EffectiveConjugationError PolarCornerBothSides
open TracialMatrixQuotient TracialLocalContractionGap ALTSignedMatrixFamily ALTContractionLift
open scoped Matrix.Norms.Frobenius ComplexOrder Topology BigOperators

noncomputable section

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S]
local notation "M₀" => Matrix I I ℂ

/-- Squared commutator normalized with the trace of the selected corner,
also when the first matrix lives in the ambient algebra. -/
def cutEnergy (Q U X : M₀) : ℝ := (‖comm U X‖ / Real.sqrt Q.trace.re) ^ 2

omit [Fintype S] [Nonempty S] in
theorem corner_ambient_energy_compare {Q : M₀} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U : unitary M₀) (V : CornerUnitary Q) (X : LocalContraction Q) (p : ℝ) (_hp : 0 ≤ p)
    (hP : ‖(U : M₀) * Q - V.val‖ / Real.sqrt Q.trace.re ≤ p) :
    cutEnergy Q U X.val ≤ 2 * cutEnergy Q V.val X.val + 8 * p ^ 2 ∧
      cutEnergy Q V.val X.val ≤ 2 * cutEnergy Q U X.val + 8 * p ^ 2 := by
  have hPos : (1 - Q).PosSemidef := by
    have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
    have he : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      simp [conjTranspose_sub, hQ.eq, sub_mul, mul_sub, hQQ]
    rw [he] at hp
    exact hp
  have h := commutator_change Q X.val (U : M₀) V.val X.property.1 X.property.2.1
    (by have ht := hPos.add X.property.2.2.1; rw [show 1 - Q + (Q - X.valᴴ * X.val) = 1 - X.valᴴ * X.val by abel] at ht; exact ht)
    (by have ht := hPos.add X.property.2.2.2; rw [show 1 - Q + (Q - X.val * X.valᴴ) = 1 - X.val * X.valᴴ by abel] at ht; exact ht)
  have hh := left_right_polar_errors_eq U Q V.val hQ V.left V.right
  have he : ‖Q * (U : M₀) - V.val‖ = ‖(U : M₀) * Q - V.val‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  rw [he, ← two_mul] at h
  have hD := div_le_div_of_nonneg_right h (Real.sqrt_nonneg Q.trace.re)
  rw [mul_div_assoc] at hD
  have ht := hD.trans (mul_le_mul_of_nonneg_left hP (by norm_num))
  have hLC := norm_sub_norm_le (comm (U : M₀) X.val) (comm V.val X.val)
  have hRC := norm_sub_norm_le (comm V.val X.val) (comm (U : M₀) X.val)
  rw [norm_sub_rev] at hRC
  let a := ‖comm (U : M₀) X.val‖ / Real.sqrt Q.trace.re
  let b := ‖comm V.val X.val‖ / Real.sqrt Q.trace.re
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a - b ≤ 2 * p := by
    rw [← sub_div]
    exact (div_le_div_of_nonneg_right hLC (Real.sqrt_nonneg _)).trans ht
  have hba : b - a ≤ 2 * p := by
    rw [← sub_div]
    exact (div_le_div_of_nonneg_right hRC (Real.sqrt_nonneg _)).trans ht
  change a ^ 2 ≤ 2 * b ^ 2 + 8 * p ^ 2 ∧ b ^ 2 ≤ 2 * a ^ 2 + 8 * p ^ 2
  constructor
  · have hh := pow_le_pow_left₀ ha (show a ≤ b + 2 * p by linarith) 2
    nlinarith only [hh, sq_nonneg (b - 2 * p)]
  · have hh := pow_le_pow_left₀ hb (show b ≤ a + 2 * p by linarith) 2
    nlinarith only [hh, sq_nonneg (a - 2 * p)]

theorem polar_energy_uniform {Q : M₀} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U : S → unitary M₀) (V : S → CornerUnitary Q)
    (X : LocalContraction Q) (K p : ℝ) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hP : ∀ s, ‖(U s : M₀) * Q - (V s).val‖ / Real.sqrt Q.trace.re ≤ p)
    (hUniform : ∀ s, cutEnergy Q (U s) X.val ≤ K * (𝔼 t, cutEnergy Q (U t) X.val))
    (s : S) : cutEnergy Q (V s).val X.val ≤
      4 * K * (𝔼 t, cutEnergy Q (V t).val X.val) + (16 * K + 8) * p ^ 2 := by
  have h (t : S) := corner_ambient_energy_compare hQ hQQ (U t) (V t) X p hp (hP t)
  have hmean := Finset.expect_le_expect (s := (Finset.univ : Finset S))
    (fun t _ => (h t).1)
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at hmean
  calc
    _ ≤ 2 * cutEnergy Q (U s) X.val + 8 * p ^ 2 := (h s).2
    _ ≤ 2 * (K * (𝔼 t, cutEnergy Q (U t) X.val)) + 8 * p ^ 2 := by
      gcongr
      exact hUniform s
    _ ≤ 2 * (K * (2 * (𝔼 t, cutEnergy Q (V t).val X.val) + 8 * p ^ 2)) + 8 * p ^ 2 := by
      gcongr
    _ = _ := by ring

section Sequence

variable {I₀ S₀ J : ℕ → Type} [∀ i, Fintype (I₀ i)] [∀ i, DecidableEq (I₀ i)]
  [∀ i, Fintype (S₀ i)] [∀ i, Nonempty (S₀ i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable {Q : ∀ i, Matrix (I₀ i) (I₀ i) ℂ} (B : ∀ i, CornerCoordinates (Q i))
variable (U : ∀ i, S₀ i → unitary (Matrix (I₀ i) (I₀ i) ℂ))
  (V : ∀ i, S₀ i → CornerUnitary (Q i))
variable (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (r i j)]
variable (T : ∀ i, CenterMaskedRankModel.Model (n i) (r i) ≃⋆ₐ[ℂ]
  Matrix (I₀ i) (I₀ i) ℂ)

abbrev cutDim (i : ℕ) := rank (B i)
local notation "d" => cutDim B
local notation "lMatrix" i => Matrix (I₀ i) (I₀ i) ℂ

def sectionMatrix (s : ∀ i, S₀ i) : BSeq d :=
  unitaryMatrix d (fun i => cornerUnitary (B i) (V i (s i)))

def relativeCommutant (l : Filter ℕ) : Subring (RingQuotient d l) :=
  Subring.centralizer (Set.range fun s => TracialMatrixQuotient.q d l (sectionMatrix B V s))

theorem mem_relativeCommutant (l : Filter ℕ) (x : RingQuotient d l) :
    x ∈ relativeCommutant B V l ↔
      ∀ s, Commute (TracialMatrixQuotient.q d l (sectionMatrix B V s)) x := by
  rw [relativeCommutant, Subring.mem_centralizer_iff]
  exact ⟨fun h s => h _ ⟨s, rfl⟩, fun h u ⟨s, hs⟩ => hs ▸ h s⟩

def coordEnergy (i : ℕ) (s : S₀ i) (X : TracialMatrixQuotient.M d i) : ℝ :=
  norm₂ d i ((cornerUnitary (B i) (V i s)).val * X - X * (cornerUnitary (B i) (V i s)).val) ^ 2

theorem coord_energy_eq (i : ℕ) (s : S₀ i) (X : TracialMatrixQuotient.M d i) :
    coordEnergy B V i s X = cutEnergy (Q i) (V i s).val (up (B i) X) := by
  have h := coords_comm_norm (B i) (up (B i) X)
    (up_support (B i) X).1 (up_support (B i) X).2 (V i s)
  rw [coords_up] at h
  exact congrArg (fun t : ℝ => t ^ 2) h

theorem coord_energy_scale (i : ℕ) (s : S₀ i) (X : TracialMatrixQuotient.M d i) (t : ℝ) :
    coordEnergy B V i s ((t : ℂ) • X) = t ^ 2 * coordEnergy B V i s X := by
  rw [coordEnergy, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    norm₂_smul_real, mul_pow, sq_abs, coordEnergy]

theorem all_sections_mean_energy (l : Filter ℕ) (X : BSeq d)
    (h : ∀ s, Commute (TracialMatrixQuotient.q d l (sectionMatrix B V s))
      (TracialMatrixQuotient.q d l X)) :
    Tendsto (fun i => 𝔼 s, coordEnergy B V i s (X.val i)) l (𝓝 0) := by
  classical
  have hpt (s : ∀ i, S₀ i) : Tendsto (fun i => coordEnergy B V i (s i) (X.val i)) l (𝓝 0) := by
    have hh := (TracialActionGeometry.commute_iff_vanishing d l (sectionMatrix B V s) X).mp (h s)
    change Tendsto (fun i => norm₂ d i ((cornerUnitary (B i) (V i (s i))).val * X.val i -
      X.val i * (cornerUnitary (B i) (V i (s i))).val)) l (𝓝 0) at hh
    simpa only [coordEnergy, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh.pow 2
  have hmax (i : ℕ) : ∃ s : S₀ i, ∀ t, coordEnergy B V i t (X.val i) ≤
      coordEnergy B V i s (X.val i) := by
    obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ
      (fun s : S₀ i => coordEnergy B V i s (X.val i)) Finset.univ_nonempty
    exact ⟨s, fun t => hs t (Finset.mem_univ _)⟩
  choose s hs using hmax
  apply tendsto_const_nhds.squeeze (hpt s)
  · exact fun i => Finset.expect_nonneg fun t _ => sq_nonneg _
  · intro i
    simpa only [Fintype.expect_const] using Finset.expect_le_expect
      (s := (Finset.univ : Finset (S₀ i))) (fun t _ => hs i t)

set_option maxHeartbeats 1800000 in
/-- The commutant of *every* coordinate-varying generator section is
precisely the selected internal rank algebra. Neither a fixed tuple nor
a specialized counterexample is used. -/
theorem relative_commutant_of_actual_mean
    (hQ : ∀ i, Q i ∈ rankAlgebra (n i) (r i) (T i))
    (l : Filter ℕ) (C K : ℝ) (hK : 0 ≤ K) (ρ p : ℕ → ℝ)
    (hr : Tendsto ρ l (𝓝 0)) (hp : Tendsto p l (𝓝 0))
    (hp₀ : ∀ i, 0 ≤ p i)
    (hPolar : ∀ i s, ‖(U i s : lMatrix i) * Q i - (V i s).val‖ /
      Real.sqrt (Q i).trace.re ≤ p i)
    (hUniform : ∀ i (X : LocalContraction (Q i)) s,
      cutEnergy (Q i) (U i s) X.val ≤ K * (𝔼 t, cutEnergy (Q i) (U i t) X.val))
    (hNear : ∀ᶠ i in l, ∀ X : LocalContraction (Q i),
      ‖X.val - ambient (n i) (r i) (T i) X.val‖ ^ 2 / (Q i).trace.re ≤
        C * (𝔼 s, cutEnergy (Q i) (V i s).val X.val) + ρ i)
    (hRev : ∀ᶠ i in l, ∀ X : LocalContraction (Q i),
      ambient (n i) (r i) (T i) X.val = X.val →
      (𝔼 s, cutEnergy (Q i) (V i s).val X.val) ≤ ρ i)
    (x : RingQuotient d l) :
    x ∈ relativeCommutant B V l ↔
      ∃ X : BSeq d, (∀ i, up (B i) (X.val i) ∈ rankAlgebra (n i) (r i) (T i)) ∧
        TracialMatrixQuotient.q d l X = x := by
  let E (i : ℕ) := cutExpectation (B i) (n i) (r i) (T i)
  have hE (i : ℕ) (X : TracialMatrixQuotient.M d i) : Contraction X → Contraction (E i X) :=
    cut_contraction (B i) (n i) (r i) (T i) (hQ i) X
  let Z := mapSeq d E hE
  have hEnergy (i : ℕ) (s : S₀ i) (X : TracialMatrixQuotient.M d i) :
      coordEnergy B V i s X = cutEnergy (Q i) (V i s).val (up (B i) X) :=
    coord_energy_eq B V i s X
  rw [mem_relativeCommutant]
  constructor
  · intro hx
    obtain ⟨X, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨t, ht, hTX⟩ := TracialContractionCoordinates.exists_scaled_gram d X
    let F (i : ℕ) := 𝔼 s, coordEnergy B V i s (X.val i)
    have hF : Tendsto F l (𝓝 0) := all_sections_mean_energy B V l X hx
    have hlim : Tendsto (fun i => C * F i + (t ^ 2)⁻¹ * ρ i) l (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hF.const_mul C).add (hr.const_mul (t ^ 2)⁻¹)
    refine ⟨Z X, fun i => (cut_fix (B i) (n i) (r i) (T i) (hQ i) _).1
      (cut_idem (B i) (n i) (r i) (T i) (hQ i) _), ?_⟩
    symm
    apply (q_eq_iff d l X (Z X)).mpr
    have hsq := hlim.sqrt
    rw [Real.sqrt_zero] at hsq
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
      (Eventually.of_forall fun i => norm₂_nonneg d i _)
    filter_upwards [hNear] with i hi
    apply Real.le_sqrt_of_sq_le
    let Y := toLocalTest (B i) ((t : ℂ) • X.val i) (hTX i).1
    have hh := hi Y
    change ‖up (B i) ((t : ℂ) • X.val i) -
      ambient (n i) (r i) (T i) (up (B i) ((t : ℂ) • X.val i))‖ ^ 2 / (Q i).trace.re ≤
      C * (𝔼 s, cutEnergy (Q i) (V i s).val (up (B i) ((t : ℂ) • X.val i))) + ρ i at hh
    simp only [← hEnergy, coord_energy_scale, ← Finset.mul_expect] at hh
    rw [← residual_coords _ _ _ _ (hQ i)] at hh
    change norm₂ d i ((t : ℂ) • X.val i - E i ((t : ℂ) • X.val i)) ^ 2 ≤
      C * (t ^ 2 * F i) + ρ i at hh
    rw [map_smul, ← smul_sub, norm₂_smul_real, abs_of_pos ht, mul_pow] at hh
    have he := (le_div_iff₀ (show 0 < t ^ 2 by positivity)).mpr
      (mul_comm (norm₂ d i (X.val i - E i (X.val i)) ^ 2) _ ▸ hh)
    change _ ≤ C * F i + (t ^ 2)⁻¹ * ρ i
    apply he.trans_eq
    field_simp
  · rintro ⟨X, hX, rfl⟩ s
    obtain ⟨t, ht, hTX⟩ := TracialContractionCoordinates.exists_scaled_gram d X
    have hFix i := (cut_fix (B i) (n i) (r i) (T i) (hQ i) (X.val i)).2 (hX i)
    have hlim : Tendsto (fun i => (t ^ 2)⁻¹ * (4 * K * ρ i + (16 * K + 8) * p i ^ 2))
        l (𝓝 0) := by
      simpa only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((hr.const_mul (4 * K)).add ((hp.pow 2).const_mul (16 * K + 8))).const_mul (t ^ 2)⁻¹
    apply (TracialActionGeometry.commute_iff_vanishing d l (sectionMatrix B V s) X).mpr
    have hsq := hlim.sqrt
    rw [Real.sqrt_zero] at hsq
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
      (Eventually.of_forall fun i => norm₂_nonneg d i _)
    filter_upwards [hRev] with i hi
    apply Real.le_sqrt_of_sq_le
    let Y := toLocalTest (B i) ((t : ℂ) • X.val i) (hTX i).1
    have hEY : ambient (n i) (r i) (T i) Y.val = Y.val := by
      apply ambient_fix
      change up (B i) ((t : ℂ) • X.val i) ∈ _
      apply (cut_fix (B i) (n i) (r i) (T i) (hQ i) _).1
      change E i ((t : ℂ) • X.val i) = _
      rw [map_smul, hFix i]
    have hpr := cut_positive (B i)
    have hIdem : Q i * Q i = Q i := by
      apply (action (B i)).injective
      change action (B i) (Q i * Q i) = action (B i) (Q i)
      rw [map_mul, action_coord, ← inflate_one, ← inflate_mul, one_mul]
    have hh := polar_energy_uniform hpr.isHermitian hIdem (U i) (V i) Y K (p i) hK
      (hp₀ i) (hPolar i) (hUniform i Y) (s i)
    have hh' := hh.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hi Y hEY) (by positivity : 0 ≤ 4 * K)) _)
    change cutEnergy (Q i) (V i (s i)).val (up (B i) ((t : ℂ) • X.val i)) ≤
      4 * K * ρ i + (16 * K + 8) * p i ^ 2 at hh'
    simp only [← hEnergy, coord_energy_scale] at hh' 
    change coordEnergy B V i (s i) (X.val i) ≤ _
    rw [inv_mul_eq_div, le_div_iff₀ (show 0 < t ^ 2 by positivity), mul_comm]
    exact hh'

end Sequence

end
end HaltingLCS.ActualSelectedBlock
