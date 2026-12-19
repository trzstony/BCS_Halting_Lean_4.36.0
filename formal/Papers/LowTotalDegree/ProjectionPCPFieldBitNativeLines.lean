module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCandidateExact
public import Papers.LowTotalDegree.ProjectionPCPNativePairSupport
import Mathlib.Tactic

/-! Exactly one code per actual inner or outer affine line, with the
native list length giving its literal uniform sampler denominator. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLines

open Turing.MultiTapeTM BCSHalting LocalVerifierSampler
open Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativeLineCandidates ProjectionPCPFieldBitNativeLineCandidateExact
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeAmbient
open ProjectionPCPNativePairSupport ProjectionPCPFieldBitLinePacking

def nativeLines (p : Input) : List NumPair := firstPairs (candidates p)

theorem nativeLines_polytime :
    ComputableInPolyTime nativeLines inputEncoding (encList numPairEncoding) :=
  firstPairs_polytime.comp candidates_polytime

theorem nativeLines_nodup (p : Input) : (nativeLines p).Nodup := firstPairs_nodup _

variable {n : ℕ} (hn : 2 < n) (flag : Bool) (m : Vector (ZMod 2) (fieldBits n + 1))
variable [Fact (Irreducible (Modulus m))] [Fintype (AdjoinRoot (Modulus m))]
variable [DecidableEq (AdjoinRoot (Modulus m))]
variable (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = fieldBits n)
variable (hLead : m.get (Fin.last (fieldBits n)) = 1)

local notation "LineQ" => Line (AdjoinRoot (Modulus m)) (ambientDim (n, flag))

include hn hLead in
theorem nativeLines_mem (c : NumPair) :
    c ∈ nativeLines ((n, flag), residueBoolWord m) ↔
      ∃ l : LineQ, canonicalPair m hm hd l = c := by
  rw [nativeLines, mem_firstPairs]
  exact candidates_mem_exact hn flag m hm hd hLead c

theorem canonicalPair_injective : Function.Injective
    (canonicalPair (d := ambientDim (n, flag)) m hm hd) := by
  intro l l' he
  apply lineCode_injective (fieldLabel m hm hd)
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

include hn hm hd hLead in
theorem nativeLines_length :
    (nativeLines ((n, flag), residueBoolWord m)).length = Fintype.card LineQ := by
  classical
  let xs := nativeLines ((n, flag), residueBoolWord m)
  have he : xs.toFinset = Finset.univ.image (canonicalPair m hm hd : LineQ → NumPair) := by
    ext c
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact nativeLines_mem hn flag m hm hd hLead c
  rw [← List.toFinset_card_of_nodup (nativeLines_nodup _)]
  change xs.toFinset.card = _
  rw [he, Finset.card_image_of_injective _ (canonicalPair_injective flag m hm hd), Finset.card_univ]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLines
