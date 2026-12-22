module
public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! A genuine projection corner carries the normalized Hilbert--Schmidt
norm with the rank fraction as its ambient squared-norm weight. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CornerTraceScaling
open Matrix Finset SlofstraSixRows
open scoped BigOperators Matrix.Norms.Frobenius
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

def coordProj (b : n → Bool) : M := Matrix.diagonal (fun i => if b i then 1 else 0)

def reduced (b : n → Bool) (X : M) :
    Matrix {i // b i = true} {i // b i = true} ℂ :=
  Matrix.submatrix X Subtype.val Subtype.val

theorem frobenius_sq {k : Type} [Fintype k] (X : Matrix k k ℂ) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · norm_cast
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity

theorem norm_sq_reduced (b : n → Bool) (X : M)
    (h₁ : coordProj b * X = X) (h₂ : X * coordProj b = X) :
    ‖reduced b X‖ ^ 2 = ‖X‖ ^ 2 := by
  have hrow (i j : n) (hi : ¬b i = true) : X i j = 0 := by
    have h := congrArg (fun A : M => A i j) h₁
    change (coordProj b * X) i j = X i j at h
    rw [coordProj, diagonal_mul, ite_eq_right hi, zero_mul] at h
    exact h.symm
  have hcol (i j : n) (hj : ¬b j = true) : X i j = 0 := by
    have h := congrArg (fun A : M => A i j) h₂
    change (X * coordProj b) i j = X i j at h
    rw [coordProj, mul_diagonal, ite_eq_right hj, mul_zero] at h
    exact h.symm
  rw [frobenius_sq, frobenius_sq]
  simp only [reduced, submatrix_apply]
  have houter := Finset.sum_subtype (p := fun i => b i = true)
    (F := inferInstanceAs (Fintype {i : n // b i = true}))
    (univ.filter (fun i => b i = true)) (by simp)
    (fun i => ∑ j : {j // b j = true}, ‖X i j‖ ^ 2)
  rw [← houter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : b i = true
  · rw [ite_eq_left hi]
    calc
      _ = ∑ j ∈ univ.filter (fun j => b j = true), ‖X i j‖ ^ 2 :=
        (Finset.sum_subtype (p := fun j => b j = true)
          (univ.filter (fun j => b j = true)) (by simp) (fun j => ‖X i j‖ ^ 2)).symm
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : b j = true
        · simp [hj]
        · simp [hj, hcol i j hj]
  · simp [hi, hrow i _ hi]

theorem trace_coordProj (b : n → Bool) :
    (coordProj b).trace.re = Fintype.card {i // b i = true} := by
  classical
  rw [coordProj, Matrix.trace_diagonal, Complex.re_sum, Fintype.card_subtype, card_eq_sum_ones]
  simp only [Nat.cast_sum, sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> norm_num

theorem positive_corner_basis (Q : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    ∃ (W : unitary M) (b : n → Bool),
      star (W : M) * Q * (W : M) = coordProj b := by
  let W := hQ.eigenvectorUnitary
  let b : n → Bool := fun i => decide (hQ.eigenvalues i = 1)
  have he := hQ.conjStarAlgAut_star_eigenvectorUnitary
  have hd : ((Unitary.conjStarAlgAut ℂ M) (star W)) Q = coordProj b := by
    have hs : diagonal (fun i => (hQ.eigenvalues i : ℂ) * hQ.eigenvalues i) =
        diagonal (fun i => (hQ.eigenvalues i : ℂ)) := by
      have hdiag := congrArg (Unitary.conjStarAlgAut ℂ M (star W)) hQQ
      rw [map_mul, he, diagonal_mul_diagonal] at hdiag
      exact hdiag
    rw [he]
    ext i j
    by_cases hij : i = j
    · subst j
      have hval := congrArg (fun A : M => A i i) hs
      simp only [diagonal_apply_eq, ← Complex.ofReal_mul, Complex.ofReal_inj] at hval
      have hz : hQ.eigenvalues i = 0 ∨ hQ.eigenvalues i = 1 := by
        rcases mul_eq_zero.mp (show hQ.eigenvalues i * (hQ.eigenvalues i - 1) = 0 by nlinarith)
          with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.mp h)
      rcases hz with h | h <;> simp [b, coordProj, h, Function.comp_def]
    · simp [coordProj, diagonal_apply_ne _ hij]
  refine ⟨W, b, ?_⟩
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] using hd

theorem normalized_reduced_eq (b : n → Bool) [Nonempty {i // b i = true}] (X : M)
    (h₁ : coordProj b * X = X) (h₂ : X * coordProj b = X) :
    ‖X‖ ^ 2 / (Fintype.card n : ℝ) =
      ((coordProj b).trace.re / (Fintype.card n : ℝ)) *
        (‖reduced b X‖ ^ 2 / (Fintype.card {i // b i = true} : ℝ)) := by
  rw [norm_sq_reduced b X h₁ h₂, trace_coordProj]
  have hc : (Fintype.card {i // b i = true} : ℝ) ≠ 0 := by positivity
  field_simp


theorem projection_corner_normalization (Q : M) (hQ : Q.IsHermitian)
    (hQQ : Q * Q = Q) (hq : Q ≠ 0) :
    ∃ (W : unitary M) (b : n → Bool) (_ : Nonempty {i // b i = true}),
      (Unitary.conjStarAlgAut ℂ M (star W)) Q = coordProj b ∧
      ∀ X : M, Q * X = X → X * Q = X →
        ‖X‖ ^ 2 / (Fintype.card n : ℝ) =
          (Q.trace.re / (Fintype.card n : ℝ)) *
          (‖reduced b ((Unitary.conjStarAlgAut ℂ M (star W)) X)‖ ^ 2 /
            (Fintype.card {i // b i = true} : ℝ)) := by
  obtain ⟨W, b, hb⟩ := positive_corner_basis Q hQ hQQ
  let E := Unitary.conjStarAlgAut ℂ M (star W)
  have hE : E Q = coordProj b := by
    simpa only [E, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] using hb
  have hbne : Nonempty {i // b i = true} := by
    by_contra! h
    have hz : coordProj b = 0 := by
      ext i j
      by_cases hij : i = j
      · subst j
        have hi : b i = false := Bool.eq_false_iff.mpr (fun hi => h.false ⟨i, hi⟩)
        simp [coordProj, hi]
      · simp [coordProj, diagonal_apply_ne _ hij]
    exact hq (E.injective (show E Q = E 0 by rw [hE, hz, map_zero]))
  refine ⟨W, b, hbne, hE, ?_⟩
  intro X hl hr
  have hleft : coordProj b * E X = E X := by rw [← hE, ← map_mul, hl]
  have hright : E X * coordProj b = E X := by rw [← hE, ← map_mul, hr]
  have hnorm : ‖E X‖ = ‖X‖ := by
    change ‖(Unitary.conjStarAlgAut ℂ M (star W)) X‖ = _
    rw [Unitary.conjStarAlgAut_apply,
      show star ((star W : unitary M) : M) = (W : M) by rw [Unitary.coe_star, star_star],
      frobenius_mul_unitary, frobenius_unitary_mul]
  have htrace : (coordProj b).trace = Q.trace := by
    rw [← hE]
    change ((Unitary.conjStarAlgAut ℂ M (star W)) Q).trace = _
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show star ((star W : unitary M) : M) * ((star W : unitary M) : M) = 1 from
        Unitary.coe_star_mul_self (star W), one_mul]
  have h := normalized_reduced_eq b (E X) hleft hright
  rwa [hnorm, htrace] at h

end Papers.LowTotalDegree.BCSHalting.CornerTraceScaling
