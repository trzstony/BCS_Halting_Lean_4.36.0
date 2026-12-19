module
public import Papers.LowTotalDegree.BCSHalting.TracialContractionCoordinates
public import Papers.LowTotalDegree.BCSHalting.TracialLocalCommutant
public import Papers.LowTotalDegree.BCSHalting.TracialHilbertCore
import Mathlib.Tactic

/-! Two-sided local estimates on the contraction ball suffice for the
whole algebraic quotient. Every bounded sequence uses one rescaling,
and the vanishing additive slack is merely multiplied by its square. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialLocalContractionGap

open Matrix Filter TracialMatrixQuotient TracialLocalCommutant
open TracialContractionCoordinates ALTContractionLift ALTSignedMatrixFamily
open EffectiveConjugationError
open scoped Matrix.Norms.Frobenius ComplexOrder Topology

variable (dim : ℕ → ℕ)
variable (E : ∀ i, M dim i →ₗ[ℂ] M dim i)
variable (hE : ∀ i X, Contraction X → Contraction (E i X))

def mapSeq (A : BSeq dim) : BSeq dim := by
  let t := (exists_scaled_gram dim A).choose
  have ht := (exists_scaled_gram dim A).choose_spec
  have hB (i : ℕ) : Contraction ((t : ℂ) • E i (A.val i)) := by
    rw [← map_smul]
    exact hE i _ (ht.2 i).1
  let c := (t : ℂ)⁻¹
  refine ⟨fun i => E i (A.val i), ⟨‖c‖, norm_nonneg _, fun i X => ?_⟩⟩
  have hc : c * (t : ℂ) = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.1.ne')
  have he : c • ((t : ℂ) • E i (A.val i)) = E i (A.val i) := by rw [smul_smul, hc, one_smul]
  have hl := left_contraction _ X (hB i)
  have hr := right_contraction _ X (opposite_contraction _ (hB i))
  constructor
  · change ‖E i (A.val i) * X‖ ≤ _
    rw [← he, smul_mul_assoc, norm_smul]
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  · change ‖X * E i (A.val i)‖ ≤ _
    rw [← he, mul_smul_comm, norm_smul]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)

theorem val_mapSeq (A : BSeq dim) (i : ℕ) : (mapSeq dim E hE A).val i = E i (A.val i) := rfl

theorem norm₂_smul_real (t : ℝ) (i : ℕ) (A : M dim i) :
    norm₂ dim i ((t : ℂ) • A) = |t| * norm₂ dim i A := by
  rw [norm₂, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, norm₂]

variable {S : Type}
def energy (U : S → BSeq dim) (i : ℕ) (X : M dim i) [Fintype S] : ℝ :=
  ∑ s, (norm₂ dim i ((U s).val i * X - X * (U s).val i)) ^ 2

theorem energy_smul [Fintype S] (U : S → BSeq dim) (i : ℕ) (X : M dim i) (t : ℝ) :
    energy dim U i ((t : ℂ) • X) = t ^ 2 * energy dim U i X := by
  unfold energy
  simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, norm₂_smul_real, mul_pow, sq_abs,
    Finset.mul_sum]

set_option maxHeartbeats 900000 in
-- Resolve the scalar rescaling without altering either Dirichlet coefficient.
include hE in
theorem commutant_of_contraction_gap [Fintype S]
    (l : Filter ℕ) (U : S → BSeq dim)
    (hIdem : ∀ i X, E i (E i X) = E i X)
    (C : ℝ) (ρ : ℕ → ℝ) (hr : Tendsto ρ l (𝓝 0))
    (hnear : ∀ᶠ i in l, ∀ (X : M dim i), Contraction X →
      norm₂ dim i (X - E i X) ^ 2 ≤ C * energy dim U i X + ρ i)
    (hrev : ∀ᶠ i in l, ∀ (X : M dim i), Contraction X → E i X = X →
      energy dim U i X ≤ ρ i)
    (x : RingQuotient dim l) :
    (∀ s, Commute (q dim l (U s)) x) ↔
      ∃ A : BSeq dim, (∀ i, E i (A.val i) = A.val i) ∧ q dim l A = x := by
  apply commutant_iff_local_image dim l U (mapSeq dim E hE)
      (fun A => ∀ i, E i (A.val i) = A.val i) (fun A i => hIdem i (A.val i)) ρ hr C
  · intro A
    obtain ⟨t, ht, hA⟩ := exists_scaled_gram dim A
    refine ⟨(t ^ 2)⁻¹, hnear.mono (fun i hi => ?_)⟩
    have hh := hi ((t : ℂ) • A.val i) (hA i).1
    rw [map_smul, ← smul_sub, norm₂_smul_real, abs_of_pos ht, mul_pow, energy_smul] at hh
    change norm₂ dim i (A.val i - E i (A.val i)) ^ 2 ≤ C * energy dim U i (A.val i) + _
    have ht' : 0 < t ^ 2 := by positivity
    have hh' := (le_div_iff₀ ht').2 (mul_comm (norm₂ dim i (A.val i - E i (A.val i)) ^ 2) _ ▸ hh)
    have he : (C * (t ^ 2 * energy dim U i (A.val i)) + ρ i) / t ^ 2 =
        C * energy dim U i (A.val i) + (t ^ 2)⁻¹ * ρ i := by
      field_simp
    exact hh'.trans_eq he
  · intro A hFix
    obtain ⟨t, ht, hA⟩ := exists_scaled_gram dim A
    refine ⟨(t ^ 2)⁻¹, hrev.mono (fun i hi => ?_)⟩
    have hE' : E i ((t : ℂ) • A.val i) = (t : ℂ) • A.val i := by rw [map_smul, hFix i]
    have hh := hi ((t : ℂ) • A.val i) (hA i).1 hE'
    rw [energy_smul] at hh
    have ht' : 0 < t ^ 2 := by positivity
    change energy dim U i (A.val i) ≤ _
    rwa [inv_mul_eq_div, le_div_iff₀ ht', mul_comm]

end Papers.LowTotalDegree.BCSHalting.TracialLocalContractionGap
