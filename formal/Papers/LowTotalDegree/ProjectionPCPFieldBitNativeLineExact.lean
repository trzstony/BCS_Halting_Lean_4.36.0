module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCode
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulus
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldLabel
import Mathlib.Tactic

/-! The canonical affine line packet from the public verifier layout,
with the full field parameter list realized by native field enumeration. -/

@[expose] public noncomputable section

namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineExact

open Turing.MultiTapeTM Polynomial BCSHalting LocalVerifierSampler CanonicalVerifierLines
open Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeAffine
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeLineCode ProjectionPCPFieldBitNativeModulus
open ProjectionPCPFieldBitNativePointCode

def chosenLineCode (p : ℕ × LineData) : Option (ℕ × ℕ) :=
  nativeLineCode (p.2, chosenFieldWords p.1)

theorem chosenLineCode_polytime :
    ComputableInPolyTime chosenLineCode (encPair encUnary lineDataEncoding)
      (encOption (encPair encNat encNat)) := by
  apply nativeLineCode_polytime.comp
  exact (ComputableInPolyTime.snd _ _).prod
    (chosenFieldWords_polytime.comp (ComputableInPolyTime.fst _ _))

local notation "Bit" => ZMod 2

section Labels

variable {k d : ℕ} (m : Vector Bit (k + 1))
  [Fact (Irreducible (Modulus m))] (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k)
  (hLead : m.get (Fin.last k) = 1)

def linePacket (a b : Fin d → (AdjoinRoot (Modulus m))) : LineData :=
  (residueBoolWord m, List.ofFn (fun i => residueBoolWord (residueEncode m hm hd (a i))),
    List.ofFn (fun i => residueBoolWord (residueEncode m hm hd (b i))))

include hLead in
theorem affineCode_exact (a b : Fin d → (AdjoinRoot (Modulus m))) (t : Vector Bit k) :
    nativePointCode (affineParameter (linePacket m hm hd a b, residueBoolWord t)) =
      (pointLabel (fieldLabel m hm hd) (a + residueDecode m t • b)).val := by
  have hdeg : (Modulus m).degree = (k : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
  unfold linePacket
  rw [affineParameter_exact]
  have he (i : Fin d) : residueAffine m t (residueEncode m hm hd (a i))
      (residueEncode m hm hd (b i)) = residueEncode m hm hd ((a + residueDecode m t • b) i) := by
    apply (Function.LeftInverse.injective (residueEncode_decode m hm hd))
    rw [residueAffine_decode m _ _ _ hLead hm hdeg,
      residueDecode_encode, residueDecode_encode, residueDecode_encode]
    rfl
  simp only [he]
  exact nativePointCode_exact (fieldLabel m hm hd)
    (fun x => residueBoolWord (residueEncode m hm hd x)) (fun _ => by simp [residueBoolWord])
    (fieldLabel_exact m hm hd) _

variable [Fintype (AdjoinRoot (Modulus m))] [DecidableEq (AdjoinRoot (Modulus m))]

include hLead in
theorem labels_exact (a b : Fin d → AdjoinRoot (Modulus m))
    (l : Line (AdjoinRoot (Modulus m)) d)
    (hl : l.val = EndToEnd.line a b) :
    (labels (linePacket m hm hd a b, (binaryTailVectors k).map residueBoolWord)).toFinset =
      (labeledLine (fieldLabel m hm hd) l).image Fin.val := by
  have he :
      labels (linePacket m hm hd a b, (binaryTailVectors k).map residueBoolWord) =
        (binaryTailVectors k).map
          (fun t => (pointLabel (fieldLabel m hm hd) (a + residueDecode m t • b)).val) := by
    simp only [labels, affineParameters, List.map_map]
    apply List.map_congr_left
    intro t _
    exact affineCode_exact m hm hd hLead a b t
  rw [he]
  ext j
  simp only [List.mem_toFinset, List.mem_map, labeledLine, Finset.mem_image, Finset.mem_map, hl]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨_, ⟨_, EndToEnd.mem_line.mpr ⟨_, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := EndToEnd.mem_line.mp hz
    refine ⟨residueEncode m hm hd t, binaryTailVectors_complete _ _, ?_⟩
    rw [residueDecode_encode, ht]
    rfl

end Labels

theorem chosenLineCode_exact {n d : ℕ} (hn : 2 < n)
    (m : Vector Bit (fieldBits n + 1)) [Fact (Irreducible (Modulus m))]
    [Fintype (AdjoinRoot (Modulus m))] [DecidableEq (AdjoinRoot (Modulus m))]
    (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = fieldBits n)
    (hLead : m.get (Fin.last (fieldBits n)) = 1)
    (a b : Fin d → AdjoinRoot (Modulus m)) (l : Line (AdjoinRoot (Modulus m)) d)
    (hl : l.val = EndToEnd.line a b) :
    chosenLineCode (n, linePacket m hm hd a b) =
      some ((first (fieldLabel m hm hd) l).val, (second (fieldLabel m hm hd) l).val) := by
  unfold chosenLineCode
  rw [chosenFieldWords_exact hn]
  exact nativeLineCode_exact_of_labels _ _ _ (labels_exact m hm hd hLead a b l hl)

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineExact
