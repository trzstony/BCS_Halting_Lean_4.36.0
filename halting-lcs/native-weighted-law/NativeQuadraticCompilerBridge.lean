import NativeQuadraticPrefixFidelity
import BinaryPairedPrefix
import NativeTilingPrefix

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true

namespace HaltingLCS.NativeQuadraticDense

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeRelatorSyntax (Output encOutput)
open HaltingLCS.NativeQuadraticPrefix (emit emit_polytime denseOutput_exact)
open HaltingLCS.NativeQuadratic (markerExpr)
open HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeWindowEnumeration (binaryPair)
open HaltingLCS.NativeAlphabet HaltingLCS.NativePalette
open HaltingLCS.RelatorFidelity HaltingLCS.DetectingSupport HaltingLCS.DesignatedCorner
open Papers.LowTotalDegree.BCSHalting

attribute [local irreducible] NativePalette.palette NativeAlphabet.fixedInput emit denseOutput

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {nq ns : ℕ}

def fixedCountedPrefix (M : Turing.TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq)
    (es : Γ ≃ Fin ns) (xs : List ℕ) : ℕ × Output :=
  let p := HaltingLCS.NativePalette.palette (HaltingLCS.NativeAlphabet.fixedInput M eq es xs)
  (p.length, emit p)

theorem fixedCountedPrefix_polytime (M : Turing.TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq)
    (es : Γ ≃ Fin ns) :
    ComputableInPolyTime (fixedCountedPrefix M eq es) (encList encNat) encOutputWithTiles := by
  let p := fun xs => HaltingLCS.NativePalette.palette (HaltingLCS.NativeAlphabet.fixedInput M eq es xs)
  have hp₀ : ComputableInPolyTime p (encList encNat)
      (encList HaltingLCS.NativeWindowEnumeration.encTileRow) :=
    HaltingLCS.NativeAlphabet.fixedSourcePalette_polytime M eq es
  have he : HaltingLCS.NativeWindowEnumeration.encTileRow =
      HaltingLCS.NativePaletteEncoding.encTileRow := rfl
  have hp : ComputableInPolyTime p (encList encNat)
      (encList HaltingLCS.NativePaletteEncoding.encTileRow) := by
    rw [← he]
    exact hp₀
  have hlen : ComputableInPolyTime (fun xs => (p xs).length) (encList encNat) encUnary :=
    (length_list HaltingLCS.NativePaletteEncoding.encTileRow).comp hp
  have hem : ComputableInPolyTime (fun xs => emit (p xs)) (encList encNat) encOutput :=
    emit_polytime.comp hp
  exact hlen.prod hem

def fixedDenseCompiler (M : Turing.TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq)
    (es : Γ ≃ Fin ns) (xs : List ℕ) : DenseOutput :=
  denseOutput (fixedCountedPrefix M eq es xs)

theorem fixedDenseCompiler_polytime (M : Turing.TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq)
    (es : Γ ≃ Fin ns) :
    ComputableInPolyTime (fixedDenseCompiler M eq es) (encList encNat) encDenseOutput :=
  denseOutput_polytime.comp (fixedCountedPrefix_polytime M eq es)

private theorem pack_length (T : Wang.TileSet) (mk : Finset (Fin T.length)) :
    (pack T mk).length = T.length := by
  simp only [pack, List.length_map, List.length_finRange]

theorem fixedCountedPrefix_eq (M : Turing.TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq)
    (es : Γ ≃ Fin ns) [DecidableEq Γ] [DecidableEq Λ] (xs : List Γ) :
    let T := NativeTilingPrefix.tiles M eq es xs
    let mk := NativeTilingPrefix.marks M eq es xs
    fixedCountedPrefix M eq es (xs.map fun a => (es a).val) = (T.length, emit (pack T mk)) := by
  dsimp only
  rw [fixedCountedPrefix, NativeTilingPrefix.palette_eq_pack, pack_length]

theorem fixedDenseCompiler_exact (M : Turing.TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq)
    (es : Γ ≃ Fin ns) [DecidableEq Γ] [DecidableEq Λ] (xs : List Γ) :
    let T := NativeTilingPrefix.tiles M eq es xs
    let mk := NativeTilingPrefix.marks M eq es xs
    let out := fixedDenseCompiler M eq es (xs.map fun a => (es a).val)
    out.1 = width T.length ∧
      out.2.1.map (value T.length) = (HaltingLCS.NativeQuadratic.relators T).map wordEval ∧
      value T.length out.2.2 = wordEval (markerExpr ((List.finRange T.length).filter (fun i => decide (i ∈ mk)))) := by
  dsimp only
  rw [fixedDenseCompiler, fixedCountedPrefix_eq]
  exact denseOutput_exact _ _

noncomputable def pairedDenseCompiler {nq ns : ℕ}
    (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
    (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns) (p : ℕ × ℕ) : DenseOutput :=
  fixedDenseCompiler HaltingLCS.PairedUniversalSource.M₀' eq es
    (HaltingLCS.BinaryUniversalPrefix.tapeCode es (Nat.pair p.1 p.2))

attribute [local irreducible] HaltingLCS.PairedUniversalSource.M₀'
  HaltingLCS.BinaryUniversalPrefix.tapeCode fixedDenseCompiler

theorem pairedDenseCompiler_polytime {nq ns : ℕ}
    (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
    (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns) :
    ComputableInPolyTime (pairedDenseCompiler eq es) (encPair encNat encNat) encDenseOutput := by
  have h : ComputableInPolyTime (fixedDenseCompiler HaltingLCS.PairedUniversalSource.M₀' eq es)
      (encList encNat) encDenseOutput :=
    fixedDenseCompiler_polytime HaltingLCS.PairedUniversalSource.M₀' eq es
  have hi : ComputableInPolyTime
      (fun p : ℕ × ℕ => HaltingLCS.BinaryUniversalPrefix.tapeCode es (Nat.pair p.1 p.2))
      (encPair encNat encNat) (encList encNat) :=
    (HaltingLCS.BinaryUniversalPrefix.tapeCode_polytime es).comp
    (binaryPair (fst encNat encNat) (snd encNat encNat))
  exact h.comp hi

end HaltingLCS.NativeQuadraticDense

#print axioms HaltingLCS.NativeQuadraticDense.fixedDenseCompiler_polytime

#print axioms HaltingLCS.NativeQuadraticDense.fixedDenseCompiler_exact
#print axioms HaltingLCS.NativeQuadraticDense.pairedDenseCompiler_polytime
