import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Bounded coordinates for star-mul-self factorizations of all normalized
state and measurement effects, independent of dimension. -/
set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem gram_diag (K : Matrix ι ι ℂ) (j : ι) :
    ((star K * K) j j).re = ∑ i, ‖K i j‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq]
  simp [Matrix.star_apply, Complex.mul_re, Complex.normSq_apply]

omit [DecidableEq ι] in
theorem gram_entry_norm_le_one (K : Matrix ι ι ℂ)
    (h : ∀ j, ((star K * K) j j).re ≤ 1) (i j : ι) :
    ‖K i j‖ ≤ 1 := by
  have hsub : ‖K i j‖ ^ 2 ≤ ∑ k, ‖K k j‖ ^ 2 :=
    Finset.single_le_sum (f := fun k : ι => ‖K k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← gram_diag] at hsub
  nlinarith [hsub.trans (h j), norm_nonneg (K i j)]

theorem density_gram_bounded (R : Matrix ι ι ℂ) (hR : R.PosSemidef)
    (ht : Matrix.trace R = 1) :
    ∃ K : Matrix ι ι ℂ, R = star K * K ∧
      ∀ i j, |(K i j).re| ≤ 1 ∧ |(K i j).im| ≤ 1 := by
  obtain ⟨K,hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  refine ⟨K,hK,fun i j => ?_⟩
  have hdiag (j : ι) : ((star K * K) j j).re ≤ 1 := by
    rw [← hK]
    have hpos (k : ι) : 0 ≤ (R k k).re := (Complex.nonneg_iff.mp (hR.diag_nonneg (i := k))).1
    have ht' : (∑ k, (R k k).re) = 1 := by
      rw [← Complex.re_sum]
      change (Matrix.trace R).re = 1
      simp [ht]
    have hsum := Finset.single_le_sum (f := fun k : ι => (R k k).re)
      (fun k _ => hpos k) (Finset.mem_univ j)
    simpa [ht'] using hsum
  have hn := gram_entry_norm_le_one K hdiag i j
  exact ⟨(Complex.abs_re_le_norm _).trans hn, (Complex.abs_im_le_norm _).trans hn⟩

theorem povm_gram_bounded [Fintype α] (E : α → Matrix ι ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (hs : ∑ a, E a = 1) (a : α) :
    ∃ K : Matrix ι ι ℂ, E a = star K * K ∧
      ∀ i j, |(K i j).re| ≤ 1 ∧ |(K i j).im| ≤ 1 := by
  obtain ⟨K,hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hE a).nonneg
  refine ⟨K,hK,fun i j => ?_⟩
  have hdiag (j : ι) : ((star K * K) j j).re ≤ 1 := by
    rw [← hK]
    have hpos (b : α) : 0 ≤ (E b j j).re := (Complex.nonneg_iff.mp ((hE b).diag_nonneg (i := j))).1
    have ht' : (∑ b, (E b j j).re) = 1 := by
      rw [← Complex.re_sum, ← Matrix.sum_apply, hs]
      simp
    have hsum := Finset.single_le_sum (f := fun b : α => (E b j j).re)
      (fun b _ => hpos b) (Finset.mem_univ a)
    simpa [ht'] using hsum
  have hn := gram_entry_norm_le_one K hdiag i j
  exact ⟨(Complex.abs_re_le_norm _).trans hn, (Complex.abs_im_le_norm _).trans hn⟩

end HaltingLCS.NativeGridFeasibility
#print axioms HaltingLCS.NativeGridFeasibility.density_gram_bounded
#print axioms HaltingLCS.NativeGridFeasibility.povm_gram_bounded
