import NativeActualRootPackets
import NativePrefixLiteralInputs
import NativeLiteralFiveFidelity
import ActualPatternDefects

/-! Use the exact enumerated marked tile system, its compiled coefficient
rows, and its padded mark. The two halting polarities refer to this same
native enumeration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
namespace HaltingLCS.NativeActualRootPackets

open Turing Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DetectingSupport HaltingLCS.DesignatedCorner
open HaltingLCS.NativeLiteralBasisBridge (CorrectRows)
open HaltingLCS.NativePrefixCoefficients HaltingLCS.NativePrefixLiteralInputs
open HaltingLCS.NativeLiteralBasisBridge HaltingLCS.NativeLiteralFiveEmission
open HaltingLCS.NativeCoefficientProduct (interpret)
open HaltingLCS.NativeWordBasis (generatorEquiv)
open HaltingLCS.PairedUniversalSource (M₀' halts_iff_index)
open HaltingLCS.NativeCoefficientRows (Row)

noncomputable section

local instance (X : Type) : DecidableEq X := Classical.decEq X
attribute [local irreducible] HaltingLCS.NativeWordArrays.words

variable {nq ns : ℕ}
variable (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
variable (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns)

def tape (p : RawInput) := TM0.Universal.input (Nat.pair p.1 p.2)
def tiles (p : RawInput) := NativeTilingPrefix.tiles M₀' eq es (tape p)
def marks (p : RawInput) : Finset (Fin (tiles eq es p).length) :=
  NativeTilingPrefix.marks M₀' eq es (tape p)
def register (p : RawInput) := registryInput (countedPrefix eq es p)

theorem halts_iff_periodic (p : RawInput) :
    ((Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2).Dom ↔
      HasDesignatedPeriodicTiling (tiles eq es p) (marks eq es p) := by
  have h := halts_iff_index (Nat.pair p.1 p.2)
  rw [Nat.unpair_pair] at h
  exact h.symm.trans (NativeTilingPrefix.halts_iff_marked_tiling M₀' eq es (tape p))

theorem prefix_tiles_exact (p : RawInput) :
    countedPrefix eq es p =
      ((tiles eq es p).length,
        NativeRelatorSyntax.emit (RelatorFidelity.pack (tiles eq es p) (marks eq es p))) := by
  unfold countedPrefix
  rw [BinaryUniversalPrefix.tapeCode_exact]
  exact fixedCountedPrefix_eq M₀' eq es (tape p)

private theorem registryInput_eq (n : ℕ) (x : NativeRelatorSyntax.Output) :
    registryInput (n,x) = ((alphabetSize n,(denseOutput (n,x)).2.1),
      pad (alphabetSize n) (denseOutput (n,x)).2.2) := rfl

attribute [local irreducible] tiles marks countedPrefix denseOutput NativeRelatorSyntax.emit
  registryInput interpret generatorEquiv LiteralTests.firstInclude literalMarker
  NativeLiteralFiveEmission.pad

private theorem padded_dense_spec (T : Wang.TileSet) (mk : Finset (Fin T.length)) :
    let d := denseOutput (T.length,NativeRelatorSyntax.emit (RelatorFidelity.pack T mk))
    (∀ a ∈ d.2.1, a.length = firstWidth T) ∧ CorrectRows T d.2.1 ∧
    (pad (count T) d.2.2).length = (HaltingLCS.NativeWordArrays.words 16 (count T)).length ∧
    interpret (generatorEquiv T.length) 16 (pad (count T) d.2.2) =
      LiteralTests.firstInclude T (literalMarker mk) := by
  obtain ⟨hw,he,hmark⟩ := dense_literalRows T mk
  refine ⟨hw,he,pad_width _ _,?_⟩
  apply Subtype.ext
  rw [pad_exact T]
  simp only [LiteralTests.firstInclude, literalMarker, Submodule.coe_inclusion]
  exact hmark

structure RegistrySpec (T : Wang.TileSet) (mk : Finset (Fin T.length))
    (out : HaltingLCS.NativeRootMassArithmetic.RegistryCompilerInput) : Prop where
  count_eq : out.1.1 = count T
  width_eq : ∀ a ∈ out.1.2, a.length = firstWidth T
  rows_correct : CorrectRows T out.1.2
  mark_width : out.2.length = (HaltingLCS.NativeWordArrays.words 16 (count T)).length
  mark_correct : interpret (generatorEquiv T.length) 16 out.2 =
    LiteralTests.firstInclude T (literalMarker mk)

private theorem registrySpec_padded (T : Wang.TileSet) (mk : Finset (Fin T.length)) :
    RegistrySpec T mk
      (registryInput (T.length,NativeRelatorSyntax.emit (RelatorFidelity.pack T mk))) := by
  rw [registryInput_eq]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := padded_dense_spec T mk
  exact ⟨rfl,h₁,h₂,h₃,h₄⟩

theorem register_spec (p : RawInput) :
    RegistrySpec (tiles eq es p) (marks eq es p) (register eq es p) := by
  unfold register
  rw [prefix_tiles_exact eq es p]
  exact registrySpec_padded (tiles eq es p) (marks eq es p)

end
end HaltingLCS.NativeActualRootPackets

#print axioms HaltingLCS.NativeActualRootPackets.halts_iff_periodic
#print axioms HaltingLCS.NativeActualRootPackets.prefix_tiles_exact
#print axioms HaltingLCS.NativeActualRootPackets.register_spec
