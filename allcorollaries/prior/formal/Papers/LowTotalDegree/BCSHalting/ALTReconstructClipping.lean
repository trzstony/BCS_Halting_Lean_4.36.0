module

public import Papers.LowTotalDegree.BCSHalting.ALTReconstructRank
public import Papers.LowTotalDegree.BCSHalting.ALTRectEnergy
public import Papers.LowTotalDegree.BCSHalting.ALTContractionLift
import Mathlib.Tactic

/-! Singular-value clipping in ALT Theorem 5.2. First clip on the ambient
space, then compress to the prescribed rectangle. Compression preserves
the contraction and cannot increase the clipping error. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTReconstructClipping

open Matrix Round ALTTraceCoverage ALTSpectralRankTrace ALTSpectralCheeger ALTHermitianCoarea
open BaseSchmidtMismatch BaseSpectralLayer ALTContractionLift ALTSignedMatrixFamily ALTRectEnergy
open SlofstraSixRows
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

theorem clip_scalar_error (s R : ℝ) (hR : 0 < R) :
    (s - min s R) ^ 2 ≤ (s ^ 2) ^ 2 / R ^ 2 := by
  by_cases h : s ≤ R
  · rw [min_eq_left h, sub_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · have h' := (lt_of_not_ge h).le
    rw [min_eq_right h']
    apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
    calc
      _ ≤ s ^ 2 * R ^ 2 := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr h')
          (sub_le_self s hR.le) 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [pow_two (s ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h' 2) (sq_nonneg s)

theorem mul_contraction (A B : M) (hA : Contraction A) (hB : Contraction B) :
    Contraction (A * B) := by
  have hE : 1 - (A * B)ᴴ * (A * B) = (1 - Bᴴ * B) + Bᴴ * (1 - Aᴴ * A) * B := by
    rw [Matrix.conjTranspose_mul]
    noncomm_ring
  unfold Contraction
  rw [hE]
  exact hB.add (hA.conjTranspose_mul_mul_same B)

theorem proj_contraction (p : M) (hp : IsProj p) : Contraction p := by
  change (1 - pᴴ * p).PosSemidef
  rw [hp.1, hp.2]
  exact hp.one_sub.posSemidef

theorem exists_ambient_clip (v : M) (R : ℝ) (hR : 0 < R) :
    ∃ B : M, Contraction B ∧ ‖v - R • B‖ ^ 2 ≤ ‖vᴴ * v‖ ^ 2 / R ^ 2 := by
  obtain ⟨U, hU, _, _, _⟩ := Matrix.exists_unitary_polar_package v
  let A := CFC.abs v
  let hA : A.IsHermitian := Matrix.isHermitian_abs v
  let w := hA.eigenvalues
  let u := hA.eigenvectorUnitary
  have hS : A = basis u (weight w) := hA.spectral_theorem
  have hw (i : d) : 0 ≤ w i := (Matrix.posSemidef_abs v).eigenvalues_nonneg i
  let c (i : d) := min (w i) R / R
  let D := basis u (weight c)
  let B := (U : M) * D
  have hc (i : d) : 0 ≤ c i ∧ c i ≤ 1 :=
    ⟨div_nonneg (le_min (hw i) hR.le) hR.le,
      (div_le_iff₀ hR).mpr (by simp only [one_mul]; exact min_le_right _ _)⟩
  have hD : D.IsHermitian := (basis_weight_pos u c (fun i => (hc i).1)).isHermitian
  have hDD : D * D = basis u (weight (fun i => c i * c i)) := by
    unfold D
    rw [← map_mul, weight_mul]
  have hE : 1 - D * D = basis u (weight (fun i => 1 - c i * c i)) := by
    rw [hDD, ← map_one (basis u), ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst j
      simp [weight, Complex.ofReal_mul]
    · simp [weight, hij, Matrix.one_apply_ne]
  refine ⟨B, ?_, ?_⟩
  · have hUU : (U : M)ᴴ * (U : M) = 1 := Unitary.coe_star_mul_self U
    change (1 - ((U : M) * D)ᴴ * ((U : M) * D)).PosSemidef
    rw [Matrix.conjTranspose_mul, hD.eq, Matrix.mul_assoc D,
      ← Matrix.mul_assoc (U : M)ᴴ (U : M) D,
      hUU, Matrix.one_mul, hE]
    exact basis_weight_pos u _ (fun i => by
      have := (hc i).2
      nlinarith only [mul_nonneg (hc i).1 (sub_nonneg.mpr this), this])
  · have hA₂ : A * A = vᴴ * v := Matrix.abs_mul_self v
    have hW : A * A = basis u (weight (fun i => w i * w i)) := by
      rw [hS, ← map_mul, weight_mul]
    have hB : v - R • B = (U : M) * (A - R • D) := by
      rw [← hU, Matrix.mul_sub, mul_smul_comm]
    have hSub : A - R • D = basis u (weight (fun i => w i - min (w i) R)) := by
      have hSm : basis u (R • weight c) = R • basis u (weight c) := by
        change (u : M) * (R • weight c) * ((star u : unitary M) : M) =
          R • ((u : M) * weight c * ((star u : unitary M) : M))
        rw [mul_smul_comm, smul_mul_assoc]
      unfold D
      rw [hS, ← hSm, ← map_sub, weight_smul]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simp only [weight, Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.ofReal_sub]
        have hC : R * c i = min (w i) R := by dsimp [c]; field_simp
        rw [hC]
      · simp [weight, hij]
    rw [hB, frobenius_unitary_mul, hSub, basis_norm, norm_sq_weight, ← hA₂,
      hW, basis_norm, norm_sq_weight, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [pow_two] using clip_scalar_error (w i) R hR

theorem exists_rectangle_clip (v p q : M) (hp : IsProj p) (hq : IsProj q)
    (hL : p * v = v) (hR : v * q = v) (R : ℝ) (hRpos : 0 < R) :
    ∃ B : M, Contraction B ∧ p * B = B ∧ B * q = B ∧
      ‖v - R • B‖ ^ 2 ≤ ‖vᴴ * v‖ ^ 2 / R ^ 2 := by
  obtain ⟨A, hA, hErr⟩ := exists_ambient_clip v R hRpos
  let B := p * A * q
  refine ⟨B, mul_contraction _ _ (mul_contraction _ _ (proj_contraction p hp) hA)
      (proj_contraction q hq), ?_, ?_, ?_⟩
  · simp only [B, ← Matrix.mul_assoc, hp.2]
  · simp only [B, Matrix.mul_assoc, hq.2]
  have h : v - R • B = p * (v - R • A) * q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hL, hR, mul_smul_comm, smul_mul_assoc]
  rw [h]
  apply le_trans _ hErr
  apply le_trans (rect_right_mul_sq_le _ _ (by
    rw [hq.1, hq.2]
    exact hq.one_sub.posSemidef))
  exact rect_left_mul_sq_le p _ (proj_contraction p hp)

end Papers.LowTotalDegree.BCSHalting.ALTReconstructClipping
