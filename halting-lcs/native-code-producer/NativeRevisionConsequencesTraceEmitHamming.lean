import NativeRevisionConsequencesTraceEmit
import NativeRevisionConsequencesTraceHammingMatrix

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTraceEmitHamming
open Classical Matrix QuantumParallelRepetition
open ExplicitCompiler OrderedEmitNames OrderedEmitValue ConcreteBaseLayout
open Papers.LowTotalDegree.BCSHalting
open AffineGameReuse ComparisonRowSampling CompactAffineTransport
open NativeRevisionConsequencesTraceCore
open NativeRevisionConsequencesTraceEmit NativeRevisionConsequencesTraceHammingMatrix
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {N : Type} [Fintype N] [Nonempty N]
variable (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B) (hsort : Sorted rows)
variable [Nonempty (Fin rows.size)] (k : ℕ)

/-- Shift only the first of the three disjoint variable-name families. -/
def shiftLeft (J : Equiv.Perm N) (A : Name → Equiv.Perm N) (v : Name) :
    Equiv.Perm N := match v with
    | .x _ _ => J⁻¹ * A v
    | _ => A v

include B hfit hsort in
private theorem shiftedRow (A : Name → Equiv.Perm N) (J : Equiv.Perm N)
    (i : Fin (emit rows k).length) :
    let r := (emit rows k)[i.val]'i.isLt
    shiftLeft J A r.a * (shiftLeft J A r.b * shiftLeft J A r.c) =
      J⁻¹ * (A r.a * (A r.b * A r.c)) := by
  have ha := list_visible_name rows B hfit hsort k i 0
  have hb := list_visible_name rows B hfit hsort k i 1
  have hc := list_visible_name rows B hfit hsort k i 2
  dsimp [literalNameAt] at ha hb hc
  dsimp
  rw [← ha,← hb,← hc]
  simp [name,variableCode,shiftLeft,mul_assoc]

private theorem normTrace_average (O : Name → Equiv.Perm N) :
    normTrace (literalAverage rows k (fun v => pm (O v))) =
      ∑ i : Fin (emit rows k).length, ((emit rows k).length : ℝ)⁻¹ *
        (if ((emit rows k)[i.val]'i.isLt).rhs then -1 else 1) *
        normTrace (pm (O ((emit rows k)[i.val]'i.isLt).a *
          (O ((emit rows k)[i.val]'i.isLt).b * O ((emit rows k)[i.val]'i.isLt).c))) := by
  simp only [literalAverage,literalProduct,map_smul,map_sum,smul_eq_mul,pm,map_mul]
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

theorem emitted_permutation_hamming (A : Name → Equiv.Perm N) (J : Equiv.Perm N)
    (ε : ℝ)
    (hε : √(entangledValue (asGame
      (RepeatedAffineData.data (BaseAffineData.data (layout rows B hfit hsort)) k)
      (repeated_width_le (layout rows B hfit hsort) (layout_width rows B hfit hsort)))) ≤ ε) :
    hamming 1 J / 2 - ε ≤
      ∑ i : Fin (emit rows k).length, ((emit rows k).length : ℝ)⁻¹ *
        hamming (A ((emit rows k)[i.val]'i.isLt).a *
          (A ((emit rows k)[i.val]'i.isLt).b * A ((emit rows k)[i.val]'i.isLt).c))
          (if ((emit rows k)[i.val]'i.isLt).rhs then J else 1) := by
  let w (_ : Fin (emit rows k).length) := ((emit rows k).length : ℝ)⁻¹
  let V (i : Fin (emit rows k).length) :=
    let r := (emit rows k)[i.val]'i.isLt
    A r.a * (A r.b * A r.c)
  let b (i : Fin (emit rows k).length) := ((emit rows k)[i.val]'i.isLt).rhs
  have hlen : ((emit rows k).length : ℝ) ≠ 0 := by
    have hrows : 0 < rows.size := by
      simpa using (Fintype.card_pos : 0 < Fintype.card (Fin rows.size))
    exact_mod_cast (show (emit rows k).length ≠ 0 from by
      rw [emit_length]
      positivity)
  apply permutation_hamming_bound w (fun _ => by dsimp [w]; positivity)
    (by simp [w,hlen]) V J b ε
  · have h := (abs_normTrace_le_complex (literalAverage rows k (fun v => pm (A v)))).trans
      ((emitted_trace_bound rows B hfit hsort k (fun v => pm (A v))
        (fun v => pm_contraction (A v))).trans hε)
    rw [normTrace_average] at h
    exact h
  · have h := (abs_normTrace_le_complex (literalAverage rows k (fun v => pm (shiftLeft J A v)))).trans
      ((emitted_trace_bound rows B hfit hsort k (fun v => pm (shiftLeft J A v))
        (fun v => pm_contraction (shiftLeft J A v))).trans hε)
    rw [normTrace_average] at h
    simp_rw [shiftedRow rows B hfit hsort k A J] at h
    exact h
end
end HaltingLCS.NativeRevisionConsequencesTraceEmitHamming
#print axioms HaltingLCS.NativeRevisionConsequencesTraceEmitHamming.emitted_permutation_hamming
