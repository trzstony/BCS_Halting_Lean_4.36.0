module

public import Papers.LowTotalDegree.RevisedTensor.CheckedListPower
import Mathlib.Tactic

/-! The spectral commutator inequality behind the M11 modulus step. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N : Type*} [Fintype N]

section

variable [DecidableEq N]

theorem rectSquare_unitary_conjugate (C U : Matrix N N ℂ)
    (hU : Uᴴ * U = 1) :
    rectSquare (U * C * Uᴴ) = rectSquare C := by
  unfold rectSquare
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have he : U * (Cᴴ * Uᴴ) * (U * C * Uᴴ) = U * (Cᴴ * C) * Uᴴ := by
    calc
      _ = U * (Cᴴ * ((Uᴴ * U) * (C * Uᴴ))) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hU, Matrix.one_mul, Matrix.mul_assoc]
  rw [he, Matrix.trace_mul_comm _ Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem abs_diagonal_commutator (t : N → ℝ) (E : Matrix N N ℂ) :
    rectSquare (E * diagonal (fun i => ((|t i| : ℝ) : ℂ)) -
      diagonal (fun i => ((|t i| : ℝ) : ℂ)) * E) ≤
    rectSquare (E * diagonal (fun i => (t i : ℂ)) - diagonal (fun i => (t i : ℂ)) * E) := by
  rw [rectSquare_entries, rectSquare_entries]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have he (a b : ℝ) :
      E j i * (a : ℂ) - (b : ℂ) * E j i = ((a - b : ℝ) : ℂ) * E j i := by
    push_cast
    ring
  rw [he, he, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal]
  have h := abs_abs_sub_abs_le_abs_sub (t i) (t j)
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  simp only [← pow_two]
  rw [← sq_abs (|t i| - |t j|), ← sq_abs (t i - t j)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem hermitian_abs_commutator {H : Matrix N N ℂ} (hH : H.IsHermitian)
    (E : Matrix N N ℂ) :
    rectSquare (E * cfc (fun r : ℝ => |r|) H - cfc (fun r : ℝ => |r|) H * E) ≤
      rectSquare (E * H - H * E) := by
  let U := hH.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U
  have hU : (U : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  have hi (C : Matrix N N ℂ) : rectSquare (F C) = rectSquare C := by
    simpa only [F, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      rectSquare_unitary_conjugate C (U : Matrix N N ℂ) hU
  have hD : H = F (diagonal fun i => (hH.eigenvalues i : ℂ)) := hH.spectral_theorem
  have hAbs : cfc (fun r : ℝ => |r|) H =
      F (diagonal fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) := hH.cfc_eq _
  have he : E = F (F.symm E) := (F.apply_symm_apply E).symm
  nth_rw 1 2 3 4 [he]
  rw [hAbs]
  conv_rhs => rw [hD]
  rw [← map_mul F, ← map_mul F, ← map_sub F, hi, ← map_mul F, ← map_mul F,
    ← map_sub F, hi]
  exact abs_diagonal_commutator _ _


theorem hermitian_cfc_abs_sqrt {H : Matrix N N ℂ} (hH : H.IsHermitian) :
    cfc (fun r : ℝ => |r|) H = CFC.sqrt (H * H) := by
  let F := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) hH.eigenvectorUnitary
  have he : cfc (fun r : ℝ => |r|) H =
      F (diagonal fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) := hH.cfc_eq _
  symm
  refine CFC.sqrt_unique ?_ ?_
  · rw [he, ← map_mul F]
    have hh := congrArg (fun B : Matrix N N ℂ => B * B) hH.spectral_theorem
    change H * H = F (diagonal fun i => (hH.eigenvalues i : ℂ)) *
      F (diagonal fun i => (hH.eigenvalues i : ℂ)) at hh
    rw [hh, ← map_mul F, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    ext i
    norm_cast
    simpa only [pow_two] using sq_abs (hH.eigenvalues i)
  · rw [he]
    apply Matrix.PosSemidef.nonneg
    have hd : (diagonal fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => by positivity
    simpa only [F, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hd.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix N N ℂ)


end

variable {J : Type*} [Fintype J]

theorem rectSquare_fromBlocks (A : Matrix N N ℂ) (B : Matrix N J ℂ)
    (C : Matrix J N ℂ) (D : Matrix J J ℂ) :
    rectSquare (fromBlocks A B C D) =
      rectSquare A + rectSquare B + rectSquare C + rectSquare D := by
  simp only [rectSquare_entries, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, sum_add_distrib]
  ring

open scoped Classical in
theorem sqrt_block_diag {A : Matrix N N ℂ} {B : Matrix J J ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (fromBlocks A 0 0 B) = fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B) := by
  refine CFC.sqrt_unique ?_ ?_
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      CFC.sqrt_mul_sqrt_self _ hA.nonneg, CFC.sqrt_mul_sqrt_self _ hB.nonneg]
  · let T := fromBlocks (CFC.sqrt (CFC.sqrt A)) 0 0 (CFC.sqrt (CFC.sqrt B))
    have hh := Matrix.posSemidef_conjTranspose_mul_self T
    have ha := (CFC.sqrt_nonneg (CFC.sqrt A)).posSemidef.isHermitian.eq
    have hb := (CFC.sqrt_nonneg (CFC.sqrt B)).posSemidef.isHermitian.eq
    simp only [T, fromBlocks_conjTranspose, Matrix.conjTranspose_zero, ha, hb,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)] at hh
    exact hh.nonneg

open scoped Classical in
/-- The lower modulus block loses at most the two matching off-diagonal
commutator costs in the Hermitian dilation. -/
theorem rectangular_modulus_commutator (G : Matrix N J ℂ)
    (E : Matrix N N ℂ) (F : Matrix J J ℂ)
    (hE : E.IsHermitian) (hF : F.IsHermitian) :
    rectSquare (F * CFC.sqrt (Gᴴ * G) - CFC.sqrt (Gᴴ * G) * F) ≤
      2 * rectSquare (E * G - G * F) := by
  let H := fromBlocks (0 : Matrix N N ℂ) G Gᴴ (0 : Matrix J J ℂ)
  let P := fromBlocks E (0 : Matrix N J ℂ) (0 : Matrix J N ℂ) F
  have hH : H.IsHermitian := by
    unfold H Matrix.IsHermitian
    simp only [fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_conjTranspose]
  have hh := hermitian_abs_commutator hH P
  have hsq : H * H = fromBlocks (G * Gᴴ) 0 0 (Gᴴ * G) := by
    simp only [H, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  rw [hermitian_cfc_abs_sqrt hH, hsq, sqrt_block_diag
    (Matrix.posSemidef_self_mul_conjTranspose G) (Matrix.posSemidef_conjTranspose_mul_self G)] at hh
  let T := CFC.sqrt (G * Gᴴ)
  let R := CFC.sqrt (Gᴴ * G)
  have h₁ : P * fromBlocks T 0 0 R - fromBlocks T 0 0 R * P =
      fromBlocks (E * T - T * E) 0 0 (F * R - R * F) := by
    simp only [P, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j) <;>
      simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, sub_self]
  have h₂ : P * H - H * P =
      fromBlocks 0 (E * G - G * F) (F * Gᴴ - Gᴴ * E) 0 := by
    simp only [P, H, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j) <;>
      simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, sub_self]
  have he : F * Gᴴ - Gᴴ * E = -(E * G - G * F)ᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hE.eq, hF.eq, neg_sub]
  change rectSquare (P * fromBlocks T 0 0 R - fromBlocks T 0 0 R * P) ≤ _ at hh
  rw [h₁, h₂, rectSquare_fromBlocks, rectSquare_fromBlocks, he, rectSquare_neg,
    rectSquare_adjoint] at hh
  simp only [rectSquare, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero,
    Complex.zero_re, add_zero, zero_add] at hh
  have hn := hsSquare_nonneg (E * T - T * E)
  change 0 ≤ rectSquare (E * T - T * E) at hn
  change rectSquare (F * R - R * F) ≤ _
  change rectSquare (E * T - T * E) + rectSquare (F * R - R * F) ≤
    rectSquare (E * G - G * F) + rectSquare (E * G - G * F) at hh
  linarith only [hh, hn]


variable {N' J' : Type*} [Fintype N'] [Fintype J']

open scoped Classical in
/-- Taking the rectangular modulus commutes with a pair of isometric lifts,
including the orthogonal complement of the input isometry. -/
theorem rectangular_modulus_lift (G : Matrix N J ℂ)
    (U : Matrix N' N ℂ) (V : Matrix J' J ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    CFC.sqrt ((U * G * Vᴴ)ᴴ * (U * G * Vᴴ)) =
      V * CFC.sqrt (Gᴴ * G) * Vᴴ := by
  let R := CFC.sqrt (Gᴴ * G)
  have hR : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hsq := CFC.sqrt_mul_sqrt_self (Gᴴ * G)
    (Matrix.posSemidef_conjTranspose_mul_self G).nonneg
  refine CFC.sqrt_unique ?_ (hR.mul_mul_conjTranspose_same V).nonneg
  change (V * R * Vᴴ) * (V * R * Vᴴ) = (U * G * Vᴴ)ᴴ * (U * G * Vᴴ)
  have he (C : Matrix J J ℂ) :
      (V * C * Vᴴ) * (V * C * Vᴴ) = V * (C * C) * Vᴴ := by
    calc
      _ = V * (C * ((Vᴴ * V) * (C * Vᴴ))) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hV, Matrix.one_mul, Matrix.mul_assoc]
  rw [he, show R * R = Gᴴ * G from hsq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]


open scoped Classical in
theorem rectSquare_isometric_lift (G : Matrix N J ℂ)
    (U : Matrix N' N ℂ) (V : Matrix J' J ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    rectSquare (U * G * Vᴴ) = rectSquare G := by
  have he : (U * G * Vᴴ)ᴴ * (U * G * Vᴴ) = V * (Gᴴ * G) * Vᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [rectSquare, rectSquare, he, Matrix.trace_mul_comm _ Vᴴ, ← Matrix.mul_assoc, hV,
    Matrix.one_mul]

end Papers.LowTotalDegree.RevisedTensor
