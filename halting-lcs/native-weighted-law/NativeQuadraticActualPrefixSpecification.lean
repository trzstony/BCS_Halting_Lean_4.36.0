import NativeQuadraticJoinedCompiler
import NativeQuadraticBasisBridge
import NativeQuadraticFiveFidelity
import NativeQuadraticFiniteModel
import NativeActualPrefixSpecification
import NativeQuadraticAnalyticFull

/-! Use the exact enumerated marked tile system, its compiled coefficient
rows, and its padded mark. The two halting polarities refer to this same
native enumeration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
namespace HaltingLCS.NativeQuadraticJoinedCompiler

open Turing Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DetectingSupport HaltingLCS.DesignatedCorner
open HaltingLCS.NativeQuadraticDense HaltingLCS.NativeQuadraticPrefix
open HaltingLCS.NativeQuadraticBasisBridge HaltingLCS.NativeQuadraticFiveEmission
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeQuadratic (relators relators_degree marker_wordEval_agrees marksList)
open HaltingLCS.NativeCoefficientProduct (interpret)
open HaltingLCS.NativeQuadraticDense (tileEquiv)
open HaltingLCS.RelatorFidelity (pack)
open HaltingLCS.PairedUniversalSource (M₀' halts_iff_index)
open HaltingLCS.NativeCoefficientRows (Row)

noncomputable section

local instance (X : Type) : DecidableEq X := Classical.decEq X
attribute [local irreducible] HaltingLCS.NativeWordArrays.words

variable {nq ns : ℕ}
variable (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
variable (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns)

open NativeActualRootPackets (tape tiles marks)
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
        NativeQuadraticPrefix.emit (RelatorFidelity.pack (tiles eq es p) (marks eq es p))) := by
  unfold countedPrefix
  rw [BinaryUniversalPrefix.tapeCode_exact]
  exact fixedCountedPrefix_eq M₀' eq es (tape p)


private theorem registryInput_eq (n : ℕ) (x : NativeRelatorSyntax.Output) :
    registryInput (n,x) = ((alphabetSize n,(denseOutput (n,x)).2.1),
      pad (alphabetSize n) (denseOutput (n,x)).2.2) := rfl

private theorem padded_dense_spec (T : Wang.TileSet) (mk : Finset (Fin T.length)) :
    let d := denseOutput (T.length,NativeQuadraticPrefix.emit (pack T mk))
    (∀ a ∈ d.2.1, a.length = firstWidth T) ∧ CorrectRows T d.2.1 ∧
    (pad (count T) d.2.2).length = (HaltingLCS.NativeWordArrays.words 4 (count T)).length ∧
    interpret (tileEquiv T.length) 4 (pad (count T) d.2.2) =
      firstInclude (A T) (actualMark T mk) := by
  let d := denseOutput (T.length,NativeQuadraticPrefix.emit (pack T mk))
  have hExact := denseOutput_exact T mk
  have hwidth : ∀ a ∈ d.2.1, a.length = firstWidth T := by
    intro a ha
    change a ∈ (denseOutput (T.length,NativeQuadraticPrefix.emit (pack T mk))).2.1 at ha
    rw [NativeQuadraticPrefix.emit_agree] at ha
    simp only [denseOutput,List.map_map,Function.comp_def] at ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact evalRow_width x (relators_degree T x hx)
  refine ⟨hwidth,hExact.2.1,pad_width _ _,?_⟩
  apply Subtype.ext
  rw [pad_exact T]
  exact hExact.2.2.trans (marker_wordEval_agrees mk)

structure RegistrySpec (T : Wang.TileSet) (mk : Finset (Fin T.length))
    (out : HaltingLCS.NativeQuadraticRegistry.RegistryCompilerInput) : Prop where
  count_eq : out.1.1 = count T
  width_eq : ∀ a ∈ out.1.2, a.length = firstWidth T
  rows_correct : CorrectRows T out.1.2
  mark_width : out.2.length = (HaltingLCS.NativeWordArrays.words 4 (count T)).length
  mark_correct : interpret (tileEquiv T.length) 4 out.2 =
    firstInclude (A T) (actualMark T mk)

private theorem registrySpec_padded (T : Wang.TileSet) (mk : Finset (Fin T.length)) :
    RegistrySpec T mk
      (registryInput (T.length,NativeQuadraticPrefix.emit (RelatorFidelity.pack T mk))) := by
  rw [registryInput_eq]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := padded_dense_spec T mk
  exact ⟨rfl,h₁,h₂,h₃,h₄⟩

theorem register_spec (p : RawInput) :
    RegistrySpec (tiles eq es p) (marks eq es p) (register eq es p) := by
  unfold register
  rw [prefix_tiles_exact eq es p]
  exact registrySpec_padded (tiles eq es p) (marks eq es p)

end
end HaltingLCS.NativeQuadraticJoinedCompiler

#print axioms HaltingLCS.NativeQuadraticJoinedCompiler.halts_iff_periodic
#print axioms HaltingLCS.NativeQuadraticJoinedCompiler.prefix_tiles_exact
#print axioms HaltingLCS.NativeQuadraticJoinedCompiler.register_spec
