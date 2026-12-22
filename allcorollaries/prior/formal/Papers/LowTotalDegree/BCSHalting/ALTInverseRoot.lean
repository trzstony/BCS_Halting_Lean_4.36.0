module

public import Papers.LowTotalDegree.BCSHalting.ALTHermitianLipschitz
public import Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! Exact inverse-square-root commutator estimate for matrices above
the identity. This pairs the two-eigenbasis HS Lipschitz estimate with
natural functoriality of matrix functional calculus. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTInverseRoot

open Matrix ALTHermitianLipschitz ALTHermitianCoarea ALTMatrixSmoothing ALTTracialEnergy
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

def invSqrt (t : ℝ) : ℝ := (Real.sqrt t)⁻¹

theorem invSqrt_lip (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |invSqrt x - invSqrt y| ≤ (1 / 2) * |x - y| := by
  let a := √x
  let b := √y
  have ha : 1 ≤ a := Real.one_le_sqrt.mpr hx
  have hb : 1 ≤ b := Real.one_le_sqrt.mpr hy
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have h₁ : (a⁻¹ - b⁻¹) = (b - a) / (a * b) := by field_simp
  have h₂ : x - y = (a - b) * (a + b) := by
    have hx' : a ^ 2 = x := Real.sq_sqrt (zero_le_one.trans hx)
    have hy' : b ^ 2 = y := Real.sq_sqrt (zero_le_one.trans hy)
    rw [← hx', ← hy']
    ring
  change |a⁻¹ - b⁻¹| ≤ _
  rw [h₁, abs_div, abs_of_nonneg (by positivity : 0 ≤ a * b), abs_sub_comm b a, h₂, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ a + b)]
  calc
    _ ≤ |a - b| := div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)
    _ ≤ _ := by
      have hh := mul_nonneg (abs_nonneg (a - b)) (show 0 ≤ a + b - 2 by linarith)
      nlinarith only [hh]

theorem one_le_eigenvalue (A : Mat) (hA : A.IsHermitian) (h : 1 ≤ A) (i : n) :
    1 ≤ hA.eigenvalues i := by
  let U := hA.eigenvectorUnitary
  let Q := BaseSchmidtMismatch.weight hA.eigenvalues
  have hQ : (basis U (Q - 1)).PosSemidef := by
    have he : A = basis U Q := hA.spectral_theorem
    rw [map_sub, map_one, ← he]
    exact Matrix.le_iff.mp h
  have hQ' : (Q - 1).PosSemidef :=
    (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U))).mp hQ
  have hi := (Complex.nonneg_iff.mp (hQ'.diag_nonneg (i := i))).1
  simp only [Matrix.sub_apply, Q, BaseSchmidtMismatch.weight, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hi
  exact sub_nonneg.mp hi

theorem spectrum_continuousOn (A : Mat) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).continuousOn f

theorem spectrum_ge_one (A : Mat) (hA : A.IsHermitian) (h : 1 ≤ A) {t : ℝ}
    (ht : t ∈ spectrum ℝ A) : 1 ≤ t := by
  rw [hA.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  exact one_le_eigenvalue A hA h i

def inverseRoot (A : Mat) : Mat := cfc invSqrt A

theorem inverseRoot_nonneg (A : Mat) : 0 ≤ inverseRoot A :=
  cfc_nonneg (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg x))

theorem inverseRoot_le_one (A : Mat) (hA : A.IsHermitian) (h : 1 ≤ A) : inverseRoot A ≤ 1 := by
  change cfc invSqrt A ≤ 1
  have hb (x : ℝ) (hx : x ∈ spectrum ℝ A) : invSqrt x ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (spectrum_ge_one A hA h hx))
  simpa only [map_one] using
    cfc_le_algebraMap invSqrt 1 A hb (spectrum_continuousOn A hA _) hA.isSelfAdjoint

theorem inverseRoot_sq (A : Mat) (hA : A.IsHermitian) (h : 1 ≤ A) (hU : IsUnit A) :
    inverseRoot A * inverseRoot A = Ring.inverse A := by
  unfold inverseRoot
  rw [← cfc_mul invSqrt invSqrt A (spectrum_continuousOn A hA _)
    (spectrum_continuousOn A hA _), ← cfc_ringInverse_id (R := ℝ) A hU hA.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  change (√x)⁻¹ * (√x)⁻¹ = x⁻¹
  rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (zero_le_one.trans (spectrum_ge_one A hA h hx))]

theorem inverseRoot_comm_bound (w : unitary Mat) (A : Mat) (hA : A.IsHermitian) (h : 1 ≤ A) :
    ‖(w : Mat) * inverseRoot A - inverseRoot A * (w : Mat)‖ ≤
      (1 / 2) * ‖(w : Mat) * A - A * (w : Mat)‖ := by
  let B := basis w A
  have hB : B.IsHermitian := by
    change star (basis w A) = basis w A
    rw [← map_star, show star A = A from hA.eq]
  have hB1 : 1 ≤ B := by
    apply Matrix.le_iff.mpr
    have hh := conjMap_pos w _ (Matrix.le_iff.mp h)
    change (basis w (A - 1)).PosSemidef at hh
    rw [map_sub, map_one] at hh
    exact hh
  have hφ : Continuous (basis w : Mat → Mat) := by
    change Continuous fun X : Mat => (w : Mat) * X * (w : Mat)ᴴ
    fun_prop
  have hMap : basis w (inverseRoot A) = inverseRoot B :=
    StarAlgHomClass.map_cfc (S := ℂ) (basis w) invSqrt A
      (spectrum_continuousOn A hA _) hφ hA.isSelfAdjoint hB.isSelfAdjoint
  rw [comm_norm_eq_conj, comm_norm_eq_conj]
  change ‖basis w (inverseRoot A) - inverseRoot A‖ ≤ (1 / 2) * ‖B - A‖
  rw [hMap, inverseRoot, inverseRoot, hB.cfc_eq, hA.cfc_eq]
  change ‖spectralMap hB invSqrt - spectralMap hA invSqrt‖ ≤ (1 / 2) * ‖B - A‖
  exact spectralMap_lipschitz B A hB hA invSqrt (1 / 2) (by norm_num)
    (fun i j => invSqrt_lip _ _ (one_le_eigenvalue B hB hB1 i) (one_le_eigenvalue A hA h j))

end Papers.LowTotalDegree.BCSHalting.ALTInverseRoot
