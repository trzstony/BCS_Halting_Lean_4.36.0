import OrderedEmitValue
import Papers.LowTotalDegree.BCSHalting.AffineProjectorTensor
import Papers.LowTotalDegree.BCSHalting.BaseAffineProjectors
import Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryCompleteness

set_option autoImplicit false

/-! Perfect completeness for the actual numeric list of comparison
equations, with one operator for each literal name. -/

namespace HaltingLCS.Positive

open Matrix ExplicitCompiler OrderedEmitNames OrderedEmitValue ConcreteBaseLayout
open Papers.LowTotalDegree.BCSHalting ComparisonRowSampling ComparisonFiberGame
open HaltingLCSBinaryComparison CompactAffineTransport ProjectiveLegalRows
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

structure LiteralSolution (rows : List FinalRow) (d : ℕ) where
  reflection : Name → Matrix (Fin d) (Fin d) ℂ
  hermitian : ∀ v, (reflection v).IsHermitian
  involution : ∀ v, reflection v * reflection v = 1
  row_commute : ∀ (i : Fin rows.length) s t,
    Commute (reflection (literalNameAt (rows[i.val]'i.isLt) s)) (reflection (literalNameAt (rows[i.val]'i.isLt) t))
  row_product : ∀ i : Fin rows.length,
    reflection (literalNameAt (rows[i.val]'i.isLt) 0) * reflection (literalNameAt (rows[i.val]'i.isLt) 1) *
      reflection (literalNameAt (rows[i.val]'i.isLt) 2) = (signBit (rows[i.val]'i.isLt).rhs : ℂ) • 1

variable (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B) (hsort : Sorted rows)
variable [Nonempty (Fin rows.size)] (k : ℕ) {m : ℕ}

set_option maxHeartbeats 1500000 in
/-- Tensor the previously checked affine marginal and transport the
operator family through the actual injective numeric name encoding. -/
def literalSolution (A : BaseGame.OperatorSolution (layout rows B hfit hsort) m) :
    LiteralSolution (emit rows k) (m ^ k) := by
  let P := AffineProjectorTensor.repeatProjectors (BaseAffineData.affineProjectors A) k
  let U (v : TypedKey rows.size B k) := reflectionFamily P v
  let R := Function.extend variableCode U (fun _ => 1)
  have re (v : TypedKey rows.size B k) :
      R (variableCode v) = U v :=
    variableCode_injective.extend_apply U (fun _ => 1) v
  have hh (v : Name) : (R v).IsHermitian := by
    by_cases hv : ∃ u, variableCode (M := rows.size) (B := B) (k := k) u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [re]
      exact reflectionFamily_hermitian P u
    · change (Function.extend variableCode U (fun _ => 1) v).IsHermitian
      rw [Function.extend_apply' _ _ _ hv]
      exact Matrix.isHermitian_one
  have hi (v : Name) : R v * R v = 1 := by
    by_cases hv : ∃ u, variableCode (M := rows.size) (B := B) (k := k) u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [re]
      exact reflectionFamily_square P u
    · change Function.extend variableCode U (fun _ => 1) v *
        Function.extend variableCode U (fun _ => 1) v = 1
      rw [Function.extend_apply' _ _ _ hv, one_mul]
  have hr (i : Fin (emit rows k).length) (s : Fin 3) :
      R (literalNameAt ((emit rows k)[i.val]'i.isLt) s) =
        U (name (typedL rows B hfit hsort k) (publicRow rows B hfit hsort k i) s) := by
    rw [← list_visible_name rows B hfit hsort k i s, re]
  have hrow (i : Fin (emit rows k).length) := row_operator_solution
    (repeated_width_le (layout rows B hfit hsort) (layout_width rows B hfit hsort)) P
    (publicRow rows B hfit hsort k i) (affine_support_at_entry rows B hfit hsort k i)
  refine ⟨R, hh, hi, ?_, ?_⟩
  · intro i s t
    rw [hr i s, hr i t]
    exact (hrow i).1 s t
  · intro i
    rw [hr i 0, hr i 1, hr i 2]
    rw [← affine_rhs_at_entry rows B hfit hsort k i]
    exact (hrow i).2

end

end HaltingLCS.Positive
