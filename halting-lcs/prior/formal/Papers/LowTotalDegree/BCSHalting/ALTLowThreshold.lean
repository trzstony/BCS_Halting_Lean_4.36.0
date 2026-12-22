module

public import Papers.LowTotalDegree.BCSHalting.ALTStackEnergy
public import Papers.LowTotalDegree.BCSHalting.ALTTheorem36
import Mathlib.Tactic

/-! Select a low spectral projection of the actual covering sum by
coarea on its negative square root. The stop condition controls the
number of eigenvalues below the smaller cutoff, not just one projector. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTLowThreshold

open Matrix Round ALTNormalizedCoarea ALTFullCoarea ALTHermitianCoarea ALTDilationFunctional
open ALTIntertwiningCoarea ALTMatrixCoarea ALTTraceCoverage ALTResolventCoverage
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]

local notation "M" => Matrix d d ℂ

def lowBit (a x : ℝ) : ℝ := if x ≤ a then 1 else 0

def lowCut (S : M) (a : ℝ) : M := cfc (lowBit a) S

theorem lowCut_basis (S : M) (hS : S.IsHermitian) (a : ℝ) :
    lowCut S a = basis hS.eigenvectorUnitary
      (BaseSchmidtMismatch.weight (fun i => lowBit a (hS.eigenvalues i))) := by
  unfold lowCut
  rw [hS.cfc_eq]
  rfl

theorem lowCut_trace (S : M) (hS : S.PosSemidef) (a : ℝ) :
    traceR (lowCut S a) = lowCount S hS a := by
  rw [lowCut_basis S hS.isHermitian, traceR_basis, traceR_weight]
  rfl

theorem lowCut_mono (S : M) (hS : S.IsHermitian) {a b : ℝ} (h : a ≤ b) :
    lowCut S a ≤ lowCut S b := by
  rw [lowCut_basis S hS, lowCut_basis S hS]
  apply basis_weight_order
  intro i
  by_cases hi : hS.eigenvalues i ≤ a
  · simp [lowBit, hi, hi.trans h]
  · simp only [lowBit, ite_eq_right hi]
    split <;> norm_num

theorem lowCut_isProj (S : M) (hS : S.IsHermitian) (a : ℝ) :
    IsProj (lowCut S a) := by
  rw [lowCut_basis S hS]
  constructor
  · change star (basis _ _) = _
    rw [← map_star]
    congr 1
    exact BaseSchmidtMismatch.weight_hermitian _
  · have hEq : (fun i => lowBit a (hS.eigenvalues i) * lowBit a (hS.eigenvalues i)) =
        (fun i => lowBit a (hS.eigenvalues i)) := by
      funext i
      unfold lowBit
      by_cases ha : hS.eigenvalues i ≤ a <;> simp [ha]
    rw [← map_mul, ALTSpectralRankTrace.weight_mul, hEq]

def negativeRoot (x : ℝ) : ℝ := -√x

theorem sqrt_cfc (S : M) (hS : S.PosSemidef) :
    CFC.sqrt S = cfc Real.sqrt S := by
  rw [CFC.sqrt_eq_real_sqrt _ (Matrix.nonneg_iff_posSemidef.mpr hS),
    cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn (by simp)]

theorem threshold_sq_iff {x t : ℝ} (hx : 0 ≤ x) (ht : t ≤ 0) :
    t ≤ -√x ↔ x ≤ t ^ 2 := by
  have he : (-t) ^ 2 = t ^ 2 := neg_sq _
  have hr : (√x) ^ 2 = x := Real.sq_sqrt hx
  calc
    t ≤ -√x ↔ √x ≤ -t := by constructor <;> intro h <;> linarith
    _ ↔ x ≤ t ^ 2 := by
      simpa only [hr, he] using (sq_le_sq₀ (Real.sqrt_nonneg x) (neg_nonneg.mpr ht)).symm

theorem lowCut_neg_sqrt (S : M) (hS : S.PosSemidef) (t : ℝ) (ht : t ≤ 0) :
    spectralCut ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.neg) t =
      lowCut S (t ^ 2) := by
  rw [spectralCut_cfc]
  have he : -CFC.sqrt S = cfc negativeRoot S := by
    unfold negativeRoot
    rw [sqrt_cfc S hS, cfc_neg]
  rw [he]
  have hComp : cfc ((posThreshold t) ∘ negativeRoot) S =
      cfc (posThreshold t) (cfc negativeRoot S) :=
    cfc_comp _ _ S hS.isHermitian
      ((S.finite_real_spectrum.image negativeRoot).continuousOn _)
      Real.continuous_sqrt.neg.continuousOn
  rw [← hComp]
  unfold lowCut
  apply cfc_congr
  intro x hx
  rw [hS.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  simp only [Function.comp_apply, posThreshold, negativeRoot, lowBit,
    threshold_sq_iff (hS.eigenvalues_nonneg i) ht]

theorem raw_to_normalized (d k z : ℝ) (hd : 0 < d) (hk : 0 < k) (hz : 0 ≤ z) :
    (√(d * k) * √z) / (4 * k * d) = (1 / 2) * √(z / (4 * k * d)) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ d * k), Real.sq_sqrt hz,
    Real.sq_sqrt (by positivity : 0 ≤ z / (4*k*d))]
  field_simp [hd.ne', hk.ne']
  ring

theorem exists_low_cut [Nonempty d] [Nonempty k] (U : k → unitary M)
    (S : M) (hS : S.PosSemidef) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ θ, a ≤ θ ∧ θ < b ∧
      (√b - √a) * normalizedEnergy U (lowCut S θ) ≤
        (1 / 2) * √(normalizedEnergy U (CFC.sqrt S)) := by
  let Y (_ : Unit) := -CFC.sqrt S
  let hY (j : Unit) : (Y j).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.neg
  obtain ⟨t, ht, ht', hE⟩ := exists_full_hermitian_threshold U Y hY (-√b) (-√a)
    (neg_lt_neg (Real.sqrt_lt_sqrt ha hab))
  have ht0 : t ≤ 0 := ht'.trans (neg_nonpos.mpr (Real.sqrt_nonneg a))
  refine ⟨t ^ 2, (threshold_sq_iff ha ht0).mp ht', ?_, ?_⟩
  · by_contra! htB
    exact (not_le_of_gt ht) ((threshold_sq_iff (ha.trans hab.le) ht0).mpr htB)
  have hC := lowCut_neg_sqrt S hS t ht0
  simp only [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, one_mul, Y, energy_neg] at hE
  rw [show -√a - -√b = √b - √a by ring] at hE
  have hE' : (√b - √a) * energy U (lowCut S (t ^ 2)) ≤
      √((Fintype.card d : ℝ) * Fintype.card k) * √(energy U (CFC.sqrt S)) := by
    rwa [hC] at hE
  have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : 0 < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold normalizedEnergy denom
  rw [← mul_div_assoc, ← raw_to_normalized _ _ _ hd hk (by unfold energy; positivity)]
  exact div_le_div_of_nonneg_right hE' (by positivity)

end Papers.LowTotalDegree.BCSHalting.ALTLowThreshold
