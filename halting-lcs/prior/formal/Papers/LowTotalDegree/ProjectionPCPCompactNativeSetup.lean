module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionWire
public import Papers.LowTotalDegree.ProjectionPCPCompactNativeCounts
public import Papers.LowTotalDegree.ProjectionPCPNativeEmitterCompose
public import Papers.LowTotalDegree.ProjectionPCPShortNativePayload
import Mathlib.Tactic

/-! Prepare the shared field and clause payload once for all the actual
native field draws. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeSetup

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity
open ProjectionPCPCompactGame ProjectionPCPCompactNativeGrid ProjectionPCPCompactNativeClausePackets
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeGrid
open ProjectionPCPFieldBitNativeLayout ProjectionPCPFieldBitNativeModulus
open ProjectionPCPShortNativePayload ProjectionPCPNativeTicketTable
open ProjectionPCPNativeEmitterCompose
open ProjectionPCPFieldBitNativeQuestionWire ProjectionPCPFieldBitNativeDrawLayout
open ProjectionPCPFieldBitNativeDrawDenominator ProjectionPCPCompactNativeCounts
open ProjectionPCPFieldBitNativeCurvePreparation ProjectionPCPFieldBitNativeColumns

def setupFor (p : CNF ℕ × List Bool) : QuerySetup :=
  (((size p.1, fieldBits (size p.1), p.2), chosenFieldWords (size p.1)), nativeClauses p.1)

attribute [local irreducible] size fieldBits chosenFieldWords nativeClauses

set_option maxHeartbeats 850000 in
-- Expose the finite product encodings before composing the checked primitives.
theorem setupFor_polytime :
    ComputableInPolyTime setupFor (encPair encCNF encBits) querySetupEncoding := by
  let ie := encPair encCNF encBits
  have hn : ComputableInPolyTime (fun p : CNF ℕ × List Bool => size p.1) ie encUnary :=
    ComputableInPolyTime.comp (f := size) (g := Prod.fst) size_polytime
      (ComputableInPolyTime.fst encCNF encBits)
  have hk : ComputableInPolyTime (fun p : CNF ℕ × List Bool => fieldBits (size p.1))
      ie encUnary := ComputableInPolyTime.comp (f := fieldBits) fieldBits_polytime hn
  have hwords : ComputableInPolyTime (fun p : CNF ℕ × List Bool => chosenFieldWords (size p.1))
      ie (encList encBits) :=
    ComputableInPolyTime.comp (f := chosenFieldWords) chosenFieldWords_polytime hn
  have hclauses : ComputableInPolyTime (fun p : CNF ℕ × List Bool => nativeClauses p.1)
      ie (encList (encList targetEncoding)) :=
    ComputableInPolyTime.comp (f := nativeClauses) (g := Prod.fst) nativeClauses_polytime
      (ComputableInPolyTime.fst encCNF encBits)
  have hp : ComputableInPolyTime (fun p : CNF ℕ × List Bool => (fieldBits (size p.1), p.2))
      ie fieldPEncoding := hk.prod (ComputableInPolyTime.snd encCNF encBits)
  have hc : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool =>
        ((size p.1, (fieldBits (size p.1), p.2)), chosenFieldWords (size p.1)))
      ie commonEncoding :=
    (hn.prod hp).prod hwords
  exact hc.prod hclauses

abbrev Prepared := QuerySetup × Counts

def preparedEncoding : Prepared ↪ List Bool := encPair querySetupEncoding countEncoding

def prepareFor (p : CNF ℕ × List Bool) : Prepared :=
  (setupFor p, counts (formulaLayout p))

theorem formulaLayout_polytime :
    ComputableInPolyTime formulaLayout (encPair encCNF encBits) layoutEncoding := by
  have hℓ : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary := by
    unfold encCNF
    fun_prop
  exact ((size_polytime.prod hℓ).comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _)

theorem prepareFor_polytime :
    ComputableInPolyTime prepareFor (encPair encCNF encBits) preparedEncoding :=
  setupFor_polytime.prod (counts_polytime.comp formulaLayout_polytime)

def modulusWord (φ : CNF ℕ) : List Bool := (formulaModulus φ).getD []

set_option maxHeartbeats 850000 in
-- Separate the option lifting from the normalization of the source CNF encoding.
theorem modulusWord_polytime : ComputableInPolyTime modulusWord encCNF encBits := by
  have hv : ComputableInPolyTime formulaModulus encCNF (encOption encBits) :=
    ComputableInPolyTime.comp (f := chosenModulus) (g := size) chosenModulus_polytime size_polytime
  have hf : ComputableInPolyTime (fun _ : CNF ℕ => ([] : List Bool)) encCNF encBits :=
    ComputableInPolyTime.const []
  unfold modulusWord
  exact ComputableInPolyTime.optionGetDWithInput (value := formulaModulus) hv hf

def prepare (φ : CNF ℕ) : Prepared := prepareFor (φ, modulusWord φ)

theorem prepare_polytime : ComputableInPolyTime prepare encCNF preparedEncoding :=
  prepareFor_polytime.comp (ComputableInPolyTime.id'.prod modulusWord_polytime)

def compiledTickets : CNF ℕ → Tickets := emitFormula prepare emitDraw

theorem compiledTickets_polytime :
    ComputableInPolyTime compiledTickets encCNF ticketsEncoding :=
  emitFormula_polytime preparedEncoding prepare emitDraw prepare_polytime emitDraw_polytime

theorem prepare_exact (φ : CNF ℕ) (m : List Bool) (h : chosenModulus (size φ) = some m) :
    prepare φ = prepareFor (φ, m) := by simp [prepare, modulusWord, formulaModulus, h]

end Papers.LowTotalDegree.ProjectionPCPCompactNativeSetup
