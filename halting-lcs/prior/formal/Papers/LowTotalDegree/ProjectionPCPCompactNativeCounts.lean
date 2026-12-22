module

public import Papers.LowTotalDegree.ProjectionPCPCompactNativeModel
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawLayout
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawDenominator
import Mathlib.Tactic

/-! The six denominator counts are lengths of the actual finite native
ranges, so the runtime performs no symbolic calculation of a field sum. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeCounts

open Turing.MultiTapeTM Cslib.Logic.PL BCSHalting LocalVerifierSampler
open ProjectionPCPCompactGame ProjectionPCPCompactCNF ProjectionPCPCompactNativeModel
open ProjectionPCPChosenParameters ProjectionPCPFieldBitChosenField
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeFieldOrder ProjectionPCPFieldBitNativeDrawDenominator
open ProjectionPCPFieldBitNativeDrawLayout ProjectionPCPFieldBitNativeLines
open ProjectionPCPFieldBitNativeDrawSupport ProjectionPCPFieldBitNativeAmbient
open ProjectionPCPFieldBitNativeNameCodec ProjectionPCPShortTables Papers.LowTotalDegree.Tuple

def counts (p : LayoutInput) : Counts :=
  ((nativeLines (keyInput false p)).length, p.1.2,
    (ambientPoints (p.1.1, false)).length, (fieldWordsFor p).length,
    (innerLinesFor p).length, (innerPointsFor p).length)

attribute [local irreducible] nativeLines ambientPoints fieldWordsFor innerLinesFor innerPointsFor

private theorem lengthBinary {X A : Type} {input : X ↪ List Bool} {enc : A ↪ List Bool}
    {f : X → List A} (h : ComputableInPolyTime f input (encList enc)) :
    ComputableInPolyTime (fun x => (f x).length) input encNat :=
  (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_list enc)).comp h

set_option maxHeartbeats 900000 in
-- Explicitly retain the layout encoding through each of the six lengths.
theorem counts_polytime :
    @ComputableInPolyTime LayoutInput Counts counts layoutEncoding countEncoding := by
  have hOuterR : ComputableInPolyTime
      (fun p : LayoutInput => nativeLines (keyInput false p)) layoutEncoding
      (encList lineWireEncoding) := nativeLines_polytime.comp (keyInput_polytime false)
  have hOuter := lengthBinary hOuterR
  have hOF : ComputableInPolyTime (fun p : LayoutInput => (p.1.1, false))
      layoutEncoding (encPair encUnary encBool) := layoutSize_polytime.prod (.const false)
  have hPointR : ComputableInPolyTime
      (fun p : LayoutInput => ambientPoints (p.1.1, false)) layoutEncoding
      (encList pointWireEncoding) := ambientPoints_polytime.comp hOF
  have hPoint := lengthBinary hPointR
  have hClause : ComputableInPolyTime (fun p : LayoutInput => p.1.2) layoutEncoding encUnary := by
    unfold layoutEncoding
    fun_prop
  have hField := lengthBinary fieldWordsFor_polytime
  have hInner := lengthBinary innerLinesFor_polytime
  have hInnerP := lengthBinary innerPointsFor_polytime
  unfold counts countEncoding
  exact hOuter.prod ((ComputableInPolyTime.unary_to_binary.comp hClause).prod
    (hPoint.prod (hField.prod (hInner.prod hInnerP))))

theorem ambient_length (n : ℕ) (hn : 2 < n) (b : Bool) :
    (ambientPoints (n,b)).length = fieldSize n ^ ambientDim (n,b) := by
  simp only [ambientPoints, List.length_map, rawAmbient_exact (n,b) hn, binaryTailVectors_length]
  simp only [ambientWidth, fieldSize, pow_mul]

variable (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)
  (v : Vector Bit (fieldBits (size φ) + 1))
  (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))
  [Fact (Irreducible (Modulus v))]
  (hlead : v.get (Fin.last (fieldBits (size φ))) = 1)

local notation "N" => size φ
local notation "F" => AdjoinRoot (Modulus v)

local instance : Finite F :=
  Finite.of_equiv (Fin (Modulus v).natDegree → Bit)
    (AdjoinRoot.powerBasisAux (Fact.out : Irreducible (Modulus v)).ne_zero).equivFun.symm.toEquiv
local instance : Fintype F := Fintype.ofFinite (α := F)
local instance : DecidableEq F := Classical.decEq _

set_option maxHeartbeats 1000000 in
-- Hold the exact modulus and numeric input size fixed throughout all six counts.
include hlead in
theorem counts_exact :
    counts (formulaLayout (φ, residueBoolWord v)) =
      actualCounts (config φ v hm hd hφ h₃) (innerDim N) := by
  have hn := size_gt_two φ hφ
  have hOuter := nativeLines_length hn false v hm hd hlead
  have hInner := nativeLines_length hn true v hm hd hlead
  have hF := chosenFieldWords_order hn v hm hd
  simp only [counts, actualCounts, formulaLayout, keyInput, fieldWordsFor, layoutSize,
    innerLinesFor,
    innerPointsFor, innerPointInput, Function.comp_apply]
  rw [hOuter, hInner, hF, List.length_ofFn, ambient_length N hn false, ambient_length N hn true]
  simp only [Fintype.card_fun, Fintype.card_fin, card_native φ v hm hd, fieldSize, ambientDim,
    length_eq, Bool.false_eq_true, ↓reduceIte]

end Papers.LowTotalDegree.ProjectionPCPCompactNativeCounts
