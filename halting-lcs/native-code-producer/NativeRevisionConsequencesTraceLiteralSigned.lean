import NativeRevisionConsequencesTraceRepeatedSigned
import SerializerPositive

/-! Preservation of signedness through the actual numeric emitter, including
all unused names (which receive the identity). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTraceLiteralSigned
open ExplicitCompiler OrderedEmitNames OrderedEmitValue ConcreteBaseLayout
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSBinaryComparison CompactAffineTransport ProjectiveLegalRows
open NativeRevisionConsequencesTraceSignedPermutation
open NativeRevisionConsequencesTraceAffineSigned NativeRevisionConsequencesTraceRepeatedSigned
open HaltingLCS.Positive
noncomputable section
variable (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B) (hsort : Sorted rows)
variable [Nonempty (Fin rows.size)] (k : ℕ) {m : ℕ}
theorem literalSolution_signed
    (A : BaseGame.OperatorSolution (layout rows B hfit hsort) m)
    (hA : ∀ v, SignedPermutation (A.reflection v)) :
    ∀ v, SignedPermutation ((literalSolution rows B hfit hsort k A).reflection v) := by
  intro v
  let P := BaseAffineData.affineProjectors A
  let U (w : TypedKey rows.size B k) := reflectionFamily
    (AffineProjectorTensor.repeatProjectors P k) w
  change SignedPermutation (Function.extend variableCode U (fun _ => 1) v)
  by_cases hv : ∃ u, variableCode (M := rows.size) (B := B) (k := k) u = v
  · obtain ⟨u,rfl⟩ := hv
    rw [variableCode_injective.extend_apply U (fun _ => 1) u]
    exact reflectionFamily_repeated_signed P
      (base_left_signed A hA) (base_right_signed A hA)
      (repeated_width_le (layout rows B hfit hsort) (layout_width rows B hfit hsort)) u
  · rw [Function.extend_apply' _ _ _ hv]
    refine ⟨Equiv.refl _,fun _ => false,fun i j => ?_⟩
    by_cases h : i = j <;> simp [Matrix.one_apply,h,
      NativeRevisionConsequencesTraceSignedPermutation.sign]

variable {X V : Type} {source : BaseGame.Layout X V}
variable {rows : Array BaseRow} {B : ℕ}

theorem serializerLiteralOperator_signed (F : PositiveSerializerFidelity source rows B)
    [Nonempty (Fin rows.size)] (k : ℕ) {m : ℕ}
    (A : BaseGame.OperatorSolution source m)
    (hA : ∀ v, SignedPermutation (A.reflection v)) :
    ∀ v, SignedPermutation ((serializerLiteralOperator F k A).reflection v) := by
  exact literalSolution_signed rows B F.fit F.sorted k (serializerOperator F A)
    (fun v => hA (F.nameAt v))
end
end HaltingLCS.NativeRevisionConsequencesTraceLiteralSigned
#print axioms HaltingLCS.NativeRevisionConsequencesTraceLiteralSigned.serializerLiteralOperator_signed
