import NativeQuadraticFiveEmission
import NativeQuadraticCompilerBridge

set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true

/-! Deterministic binary composition from the halting prefix to all five
literal weighted occurrence arrays and the separate marked generator. -/

namespace HaltingLCS.NativeQuadraticFiveEmission

open Turing Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeRelatorSyntax (Output encOutput)
open HaltingLCS.NativeQuadraticDense
open HaltingLCS.NativeQuadraticPrefix (emit)
open HaltingLCS.NativeLiteralFiveEmission (WeightedWord Letter encWeightedWord encLetter markerPair root root_polytime)
open HaltingLCS.NativeAlphabet
open HaltingLCS.NativeWindowEnumeration (binaryPair)

attribute [local irreducible] HaltingLCS.NativePalette.palette HaltingLCS.NativeAlphabet.fixedInput
attribute [local irreducible] emit denseOutput fromDense pad

abbrev Result := List WeightedWord × Letter
def encResult : Result ↪ List Bool := encPair (encList encWeightedWord) encLetter

noncomputable def compileDense (n : ℕ) (D : DenseOutput) : Result :=
  (fromDense (n, D.2.1), root markerPair (pad n D.2.2) false)

theorem compileDense_polytime :
    ComputableInPolyTime (fun p : ℕ × DenseOutput => compileDense p.1 p.2)
      (encPair encUnary encDenseOutput) encResult := by
  have hn := fst encUnary encDenseOutput
  have hD := snd encUnary encDenseOutput
  have hW := fromDense_polytime.comp (hn.prod hD.snd'.fst')
  have hm := pad_polytime.comp (hn.prod hD.snd'.snd')
  exact hW.prod (root_polytime hm markerPair false)

noncomputable def compileTokens (p : ℕ × Output) : Result :=
  compileDense (alphabetSize p.1) (denseOutput p)

theorem compileTokens_polytime :
    ComputableInPolyTime compileTokens encOutputWithTiles encResult :=
  compileDense_polytime.comp ((alphabetSize_polytime.comp (fst encUnary encOutput)).prod denseOutput_polytime)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {nq ns : ℕ}

noncomputable def fixedFiveCompiler (M : TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns)
    (xs : List ℕ) : Result :=
  compileTokens (fixedCountedPrefix M eq es xs)

theorem fixedFiveCompiler_polytime (M : TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) :
    ComputableInPolyTime (fixedFiveCompiler M eq es) (encList encNat) encResult :=
  compileTokens_polytime.comp (fixedCountedPrefix_polytime M eq es)

noncomputable def pairedFiveCompiler {nq ns : ℕ}
    (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
    (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns) (p : ℕ × ℕ) : Result :=
  fixedFiveCompiler HaltingLCS.PairedUniversalSource.M₀' eq es
    (HaltingLCS.BinaryUniversalPrefix.tapeCode es (Nat.pair p.1 p.2))

attribute [local irreducible] HaltingLCS.PairedUniversalSource.M₀'
  HaltingLCS.BinaryUniversalPrefix.tapeCode fixedFiveCompiler

theorem pairedFiveCompiler_polytime {nq ns : ℕ}
    (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
    (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns) :
    ComputableInPolyTime (pairedFiveCompiler eq es) (encPair encNat encNat) encResult := by
  have h : ComputableInPolyTime (fixedFiveCompiler HaltingLCS.PairedUniversalSource.M₀' eq es)
      (encList encNat) encResult :=
    fixedFiveCompiler_polytime HaltingLCS.PairedUniversalSource.M₀' eq es
  have hi : ComputableInPolyTime
      (fun p : ℕ × ℕ => HaltingLCS.BinaryUniversalPrefix.tapeCode es (Nat.pair p.1 p.2))
      (encPair encNat encNat) (encList encNat) :=
    (HaltingLCS.BinaryUniversalPrefix.tapeCode_polytime es).comp
    (binaryPair (fst encNat encNat) (snd encNat encNat))
  exact h.comp hi

end HaltingLCS.NativeQuadraticFiveEmission

#print axioms HaltingLCS.NativeQuadraticFiveEmission.pairedFiveCompiler_polytime
