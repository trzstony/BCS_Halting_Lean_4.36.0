import NativeRevisionConsequencesTraceLiteralSigned
import NativeRevisionConsequencesTracePermutationFamily
import NativeGeneralLawBundle
import NativeCompactTaggedDigitization

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTraceCompactSigned
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LocalWeighted HaltingLCS.NativePackedActive HaltingLCS.NativeLocalTemplates
open HaltingLCS.NativeOrderedEmitter HaltingLCS.NativeRowSyntax
open HaltingLCS.WeightedRowCopy
open HaltingLCS.ExplicitCompiler (BaseRow)
open HaltingLCS.SortedBaseRows (sortAll orderedEmit)
open NativeRevisionConsequencesTraceLiteralSigned
open NativeRevisionConsequencesTraceSignedPermutation
noncomputable section

variable (L : ℕ) (x : SignedInput)
variable (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L)
variable (hs : 4 * x.2.length + 3 ≤ L)
local notation "br" => originalWeightedRows (compactRows (compileSigned L x))
local notation "ν" => fun q => ratMass (signedMass x q)

include h hs in
/-- The literal encoded output obtains a signed-permutation solution,
not just an arbitrary involutory solution. -/
theorem compileCompactFinal_positive_signed (k : ℕ)
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (hPos : ∀ i, 0 < ν i)
    (hBase : ∃ m, 0 < m ∧ ∃ A : BaseGame.OperatorSolution
      (uniformLayout (signedRels x) x.2 ν) m, ∀ v, SignedPermutation (A.reflection v)) :
    let rows := orderedEmit (literalCopyArray br) k
    compileCompactFinal L k x = rows.map encodeFinal ∧
      ∃ d, 0 < d ∧ ∃ S : HaltingLCS.Positive.LiteralSolution rows d,
        ∀ v, SignedPermutation (S.reflection v) := by
  let F := nativeCompactWeightedFidelity L x h hs hValid hPos
  let hN := uniformRowNonempty (signedRels x) x.2 ν hPos
  have hRaw : Nonempty (Fin (literalCopyArray br).size) :=
    ⟨F.copyEquiv.symm (Classical.choice hN)⟩
  let _ : Nonempty (Fin (sortAll (literalCopyArray br)).size) :=
    ⟨(finCongr (HaltingLCS.SortedBaseRows.sortAll_size (literalCopyArray br))).symm
      (Classical.choice hRaw)⟩
  obtain ⟨m,hm,A,hA⟩ := hBase
  exact ⟨compileCompactFinal_exact L k x h hs hValid,
    m ^ k,Nat.pow_pos hm,HaltingLCS.Positive.serializerLiteralOperator F.copiedPositive k A,
      serializerLiteralOperator_signed F.copiedPositive k A hA⟩
end
end HaltingLCS.NativeRevisionConsequencesTraceCompactSigned
#print axioms HaltingLCS.NativeRevisionConsequencesTraceCompactSigned.compileCompactFinal_positive_signed
