module

public import Papers.LowTotalDegree.ProjectionPCPCompactGame
public import Papers.LowTotalDegree.ProjectionPCPCompactNativeRank
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeGrid
import Mathlib.Tactic

/-! Every original numerical literal is sent to its exact compact
outer grid point, with no search over large numerical labels. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeGrid

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity SAT
open Papers.LowTotalDegree.Tuple
open ProjectionPCPCompactCNF ProjectionPCPCompactGame ProjectionPCPCompactNativeRank
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeGrid

theorem size_polytime : ComputableInPolyTime size encCNF encUnary :=
  ComputableInPolyTime.unary_add' (ComputableInPolyTime.encoding_length encCNF) (.const 2)

def nativeVariableGrid (p : CNF ℕ × ℕ) : List (List Bool) :=
  nativeGrid (size p.1, varRank p)

theorem nativeVariableGrid_polytime :
    ComputableInPolyTime nativeVariableGrid rankEncoding (encList encBits) :=
  nativeGrid_polytime.comp
    ((size_polytime.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.unary_to_binary.comp varRank_polytime))

def slotFin (φ : CNF ℕ) (hφ : 0 < φ.length) :
    Variable φ ↪ Fin (base (size φ) ^ outerDim (size φ)) :=
  ⟨fun x => ⟨slot φ x, (slot_lt_input φ x).trans_le
       (Nat.le_pow_clog (base_gt_one (size_gt_two φ hφ)) _)⟩,
    fun _ _ h => slot_injective φ (congrArg Fin.val h)⟩

def nativePlace (φ : CNF ℕ) (hφ : 0 < φ.length) :
    Variable φ ↪ (Fin (outerDim (size φ)) → Fin (base (size φ))) :=
  (slotFin φ hφ).trans finFunctionFinEquiv.symm.toEmbedding

def nativeFieldGrid (φ : CNF ℕ) (hφ : 0 < φ.length)
    (m : Vector (ZMod 2) (fieldBits (size φ) + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = fieldBits (size φ)) :
    Fin (base (size φ)) ↪ AdjoinRoot (Modulus m) :=
  (Fin.castLEEmb (grid_le_field (size φ) (size_gt_two φ hφ))).trans
    (fieldLabel m hm hd).symm.toEmbedding

theorem nativeVariableGrid_exact (φ : CNF ℕ) (hφ : 0 < φ.length)
    (m : Vector (ZMod 2) (fieldBits (size φ) + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = fieldBits (size φ)) (v : ℕ) :
    nativeVariableGrid (φ, v) = List.ofFn (fun i : Fin (outerDim (size φ)) =>
      residueBoolWord (residueEncode m hm hd
        (nativeFieldGrid φ hφ m hm hd (nativePlace φ hφ (compress φ v) i)))) := by
  change nativeGrid (size φ, varRank (φ, v)) = _
  rw [← slot_compress φ v]
  change nativeGrid (size φ, (slotFin φ hφ (compress φ v)).val) = _
  rw [nativeGrid_exact]
  apply congrArg List.ofFn
  funext i
  exact label_word_exact m hm hd
    (Fin.castLEEmb (grid_le_field (size φ) (size_gt_two φ hφ))
      (nativePlace φ hφ (compress φ v) i))

end Papers.LowTotalDegree.ProjectionPCPCompactNativeGrid
