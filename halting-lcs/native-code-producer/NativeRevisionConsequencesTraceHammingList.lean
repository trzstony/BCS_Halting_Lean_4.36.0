import NativeRevisionConsequencesTraceNegative
import NativeRevisionConsequencesTraceHammingMatrix

/-! Apply the two signed trace inequalities to arbitrary permutation
assignments of the actual decoded output. The second assignment shifts
only the left name family by J⁻¹. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTraceHammingList
open Classical Matrix QuantumParallelRepetition
open ExplicitCompiler OrderedEmitValue
open Papers.LowTotalDegree.BCSHalting
open NativeRevisionConsequencesTraceNegative NativeRevisionConsequencesTraceEmit
open NativeRevisionConsequencesTraceHammingMatrix NativeRevisionConsequencesTraceCore
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {N : Type} [Fintype N] [Nonempty N]

private def shiftLeft (J : Equiv.Perm N) (A : Name → Equiv.Perm N) (v : Name) :
    Equiv.Perm N := match v with
    | .x _ _ => J⁻¹ * A v
    | _ => A v

private theorem shift_left (J : Equiv.Perm N) (A : Name → Equiv.Perm N) (v : Name)
    (h : NativeFinalListGame.nameSlot v = 0) :
    shiftLeft J A v = J⁻¹ * A v := by
  cases v <;> simp_all [NativeFinalListGame.nameSlot,shiftLeft]

private theorem shift_other (J : Equiv.Perm N) (A : Name → Equiv.Perm N) (v : Name)
    (h : NativeFinalListGame.nameSlot v ≠ 0) :
    shiftLeft J A v = A v := by
  cases v <;> simp_all [NativeFinalListGame.nameSlot,shiftLeft]

private theorem normTrace_average (L : List FinalRow) (O : Name → Equiv.Perm N) :
    normTrace (traceListAverage L (fun v => pm (O v))) =
      ∑ i : Fin L.length, (L.length : ℝ)⁻¹ *
        (if (L[i.val]'i.isLt).rhs then -1 else 1) *
        normTrace (pm (O (L[i.val]'i.isLt).a *
          (O (L[i.val]'i.isLt).b * O (L[i.val]'i.isLt).c))) := by
  simp only [traceListAverage,literalProduct,map_smul,map_sum,smul_eq_mul,pm,map_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem abs_normTrace_le_complex (A : Matrix N N ℂ) :
    |normTrace A| ≤ ‖A.trace / (Fintype.card N : ℂ)‖ := by
  have he : normTrace A = (A.trace / (Fintype.card N : ℂ)).re := by
    rw [normTrace_apply]
    simp [Complex.div_re]
    have h : (Fintype.card N : ℝ) ≠ 0 := by positivity
    field_simp
  rw [he]
  exact Complex.abs_re_le_norm _

theorem trace_to_hamming (L : List FinalRow) [Nonempty (Fin L.length)]
    (hslot : ∀ i : Fin L.length, ∀ s : Fin 3,
      NativeFinalListGame.nameSlot (literalNameAt (L[i.val]'i.isLt) s) = s)
    (ε : ℝ) (A : Name → Equiv.Perm N) (J : Equiv.Perm N)
    (htrace : ∀ O : Name → Matrix N N ℂ, (∀ v, ‖O v‖ ≤ 1) →
      ‖(traceListAverage L O).trace / (Fintype.card N : ℂ)‖ ≤ ε) :
    hamming 1 J / 2 - ε ≤
      ∑ i : Fin L.length, (L.length : ℝ)⁻¹ *
        hamming (A (L[i.val]'i.isLt).a * (A (L[i.val]'i.isLt).b * A (L[i.val]'i.isLt).c))
          (if (L[i.val]'i.isLt).rhs then J else 1) := by
  let w (_ : Fin L.length) := (L.length : ℝ)⁻¹
  let V (i : Fin L.length) := A (L[i.val]'i.isLt).a *
    (A (L[i.val]'i.isLt).b * A (L[i.val]'i.isLt).c)
  let b (i : Fin L.length) := (L[i.val]'i.isLt).rhs
  have hn : (L.length : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by simpa using (Fintype.card_pos :
      0 < Fintype.card (Fin L.length))))
  have hshift (i : Fin L.length) :
      shiftLeft J A (L[i.val]'i.isLt).a *
        (shiftLeft J A (L[i.val]'i.isLt).b * shiftLeft J A (L[i.val]'i.isLt).c) = J⁻¹ * V i := by
    have ha := hslot i 0
    have hb := hslot i 1
    have hc := hslot i 2
    simp [literalNameAt] at ha hb hc
    rw [shift_left J A _ ha,shift_other J A _ (by rw [hb]; decide),
      shift_other J A _ (by rw [hc]; decide)]
    simp [V,mul_assoc]
  apply permutation_hamming_bound w (fun _ => by dsimp [w]; positivity)
    (by simp [w,hn]) V J b ε
  · have h := (abs_normTrace_le_complex (traceListAverage L (fun v => pm (A v)))).trans
      (htrace (fun v => pm (A v)) (fun v => pm_contraction (A v)))
    rw [normTrace_average] at h
    exact h
  · have h := (abs_normTrace_le_complex (traceListAverage L (fun v => pm (shiftLeft J A v)))).trans
      (htrace (fun v => pm (shiftLeft J A v)) (fun v => pm_contraction (shiftLeft J A v)))
    rw [normTrace_average] at h
    simp_rw [hshift] at h
    exact h

end
end HaltingLCS.NativeRevisionConsequencesTraceHammingList
#print axioms HaltingLCS.NativeRevisionConsequencesTraceHammingList.trace_to_hamming
