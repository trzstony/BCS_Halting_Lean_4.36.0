import NativePrefixCompilerBridge
import NativeLiteralBasisBridge

set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency true

/-! The exact input to the two selected literal sampling bases, originating
in the checked fixed-machine native token stream. -/

namespace HaltingLCS.NativePrefixLiteralInputs

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.RelatorFidelity HaltingLCS.NativePrefixCoefficients
open HaltingLCS.NativeLiteralBasisBridge HaltingLCS.NativeCoefficientProduct
open HaltingLCS.DetectingSupport HaltingLCS.DesignatedCorner

attribute [local irreducible] HaltingLCS.NativeWordArrays.words denseOutput
  HaltingLCS.NativeRelatorSyntax.emit

theorem dense_literalRows (T : Wang.TileSet) (marks : Finset (Fin T.length)) :
    let out := denseOutput (T.length, HaltingLCS.NativeRelatorSyntax.emit (pack T marks))
    (∀ a ∈ out.2.1, a.length = firstWidth T) ∧
      CorrectRows T out.2.1 ∧
      (interpret (tileEquiv T.length) 8 out.2.2).val = wordEval (markExpression marks) := by
  have hw := denseOutput_widths T marks
  have he := denseOutput_exact T marks
  dsimp only
  refine ⟨?_, ?_, he.2.2⟩
  · intro a ha
    exact (hw.2.1 a ha).trans hw.1
  · exact he.2.1

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
variable {nq ns : ℕ}

theorem fixedDense_literalRows (M : Turing.TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq)
    (es : Γ ≃ Fin ns) (xs : List Γ) :
    let T := NativeTilingPrefix.tiles M eq es xs
    let marks := NativeTilingPrefix.marks M eq es xs
    let out := fixedDenseCompiler M eq es (xs.map fun a => (es a).val)
    (∀ a ∈ out.2.1, a.length = firstWidth T) ∧
      CorrectRows T out.2.1 ∧
      (interpret (tileEquiv T.length) 8 out.2.2).val = wordEval (markExpression marks) := by
  dsimp only
  rw [fixedDenseCompiler, fixedCountedPrefix_eq]
  exact dense_literalRows _ _

end HaltingLCS.NativePrefixLiteralInputs

#print axioms HaltingLCS.NativePrefixLiteralInputs.fixedDense_literalRows
