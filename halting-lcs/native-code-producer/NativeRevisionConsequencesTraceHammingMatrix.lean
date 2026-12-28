import NativeRevisionConsequencesTraceCore
import NativeRevisionConsequencesHamming
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Exact bridge between permutation normalized trace and Hamming
distance for arbitrary (not necessarily involutory or commuting)
negative assignments. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTraceHammingMatrix
open Classical Matrix
open NativeRevisionConsequencesTraceCore
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : Type} [Fintype N] [Nonempty N]
abbrev P := Equiv.Perm N

def hamming (p q : P (N := N)) : ℝ :=
  (∑ i : N, if p i = q i then (0 : ℝ) else 1) / Fintype.card N

def pm (p : P (N := N)) : Matrix N N ℂ := Matrix.permMatrixHom p

theorem pm_contraction (p : P (N := N)) : ‖pm p‖ ≤ 1 := Matrix.permMatrix_l2_opNorm_le _

theorem hamming_symm (p q : P (N := N)) : hamming p q = hamming q p := by
  unfold hamming
  simp only [eq_comm]

theorem hamming_triangle (a b c : P (N := N)) : hamming a c ≤ hamming a b + hamming b c := by
  unfold hamming
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : a i = c i
  · simp [h]
    split <;> split <;> norm_num
  · by_cases h' : a i = b i
    · have hn : b i ≠ c i := fun he => h (h'.trans he)
      simp [h',hn]
    · by_cases h'' : b i = c i <;> simp [h,h',h'']

private theorem fix_iff (p q : P (N := N)) (i : N) :
    (q⁻¹ * p)⁻¹ i = i ↔ p i = q i := by
  rw [_root_.mul_inv_rev,Equiv.Perm.mul_apply,inv_inv]
  change p.symm (q i) = i ↔ p i = q i
  exact (p.symm_apply_eq).trans eq_comm

theorem normalized_trace_hamming (p q : P (N := N)) :
    normTrace (pm (q⁻¹ * p)) = 1 - hamming p q := by
  rw [normTrace_apply]
  have ht : (pm (q⁻¹ * p)).trace.re =
      ∑ i : N, if p i = q i then (1 : ℝ) else 0 := by
    simp only [pm, Matrix.permMatrixHom_apply,Matrix.trace,Matrix.diag_apply,
      Equiv.Perm.permMatrix,PEquiv.toMatrix,Equiv.toPEquiv_apply,Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (q⁻¹ * p)⁻¹ i = i ↔ p i = q i := fix_iff p q i
    by_cases h : p i = q i
    · have h' : p.symm (q i) = i := (p.symm_apply_eq).mpr h.symm
      simp [Matrix.of_apply,h,h']
    · have h' : p.symm (q i) ≠ i := fun e => h ((p.symm_apply_eq).mp e).symm
      simp [Matrix.of_apply,h,h']
  rw [ht,hamming]
  have hN : (Fintype.card N : ℝ) ≠ 0 := by positivity
  have hsum : (∑ i : N, if p i = q i then (1 : ℝ) else 0) +
      (∑ i : N, if p i = q i then (0 : ℝ) else 1) = (Fintype.card N : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hh (i : N) : (if p i = q i then (1 : ℝ) else 0) +
        (if p i = q i then (0 : ℝ) else 1) = 1 := by split <;> simp_all
    simp [hh]
  apply (div_eq_iff hN).mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hN]
  linarith

/-- Both trace estimates use only ordinary permutation assignments, with
J^{-1} multiplying the first factor in the second estimate. Their
difference is the difference of the two Hamming distances. -/
theorem permutation_hamming_bound {I : Type} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (V : I → P (N := N)) (J : P (N := N)) (b : I → Bool) (eps : ℝ)
    (h₀ : |∑ i, w i * (if b i then -1 else 1) * normTrace (pm (V i))| ≤ eps)
    (h₁ : |∑ i, w i * (if b i then -1 else 1) * normTrace (pm (J⁻¹ * V i))| ≤ eps) :
    hamming 1 J / 2 - eps ≤ ∑ i, w i * hamming (V i) (if b i then J else 1) := by
  let s (i : I) := (if b i then (-1:ℝ) else 1) * normTrace (pm (V i))
  let t (i : I) := (if b i then (-1:ℝ) else 1) * normTrace (pm (J⁻¹ * V i))
  let fail (i : I) := hamming (V i) (if b i then J else 1)
  let other (i : I) := hamming (V i) (if b i then 1 else J)
  have hs : |∑ i, w i * s i| ≤ eps := by simpa only [s,mul_assoc] using h₀
  have ht' : |∑ i, w i * t i| ≤ eps := by simpa only [t,mul_assoc] using h₁
  have hV (i : I) : normTrace (pm (V i)) = 1 - hamming (V i) 1 := by
    simpa only [inv_one,one_mul] using normalized_trace_hamming (V i) 1
  have he (i : I) : s i - t i = other i - fail i := by
    simp only [s,t,other,fail,hV,normalized_trace_hamming]
    cases h : b i <;> simp
  have htri (i : I) : hamming 1 J ≤ fail i + other i := by
    have hh := hamming_triangle 1 (V i) J
    rw [hamming_symm 1 (V i)] at hh
    cases h : b i <;> simp [fail,other,h] <;> linarith
  exact NativeRevisionConsequencesHamming.hamming_of_trace_bounds w s t fail other eps
    (hamming 1 J) hw ht hs ht' he htri

end
end HaltingLCS.NativeRevisionConsequencesTraceHammingMatrix
#print axioms HaltingLCS.NativeRevisionConsequencesTraceHammingMatrix.permutation_hamming_bound
