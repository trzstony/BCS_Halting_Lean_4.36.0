module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLayout
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldLabel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import Mathlib.Tactic

/-! Compute the outer radix-grid address of a compact variable, in the
same field digit labels and coefficient order as the native sampler. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeGrid

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeLayout

def digit (p : (ℕ × ℕ) × ℕ) : ℕ :=
  p.1.2 / (base p.1.1) ^ p.2 % base p.1.1

def digitEncoding : ((ℕ × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encUnary encNat) encUnary

theorem digit_polytime : ComputableInPolyTime digit digitEncoding encNat := by
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) digitEncoding encUnary := by
    unfold digitEncoding
    fun_prop
  have hb := ComputableInPolyTime.unary_to_binary.comp (base_polytime.comp hn)
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) digitEncoding encUnary :=
    ComputableInPolyTime.snd _ _
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) digitEncoding encNat := by
    unfold digitEncoding
    fun_prop
  have hdiv := ComputableInPolyTime.binary_div.comp
    (hv.prod (ComputableInPolyTime.binary_pow' hb hi))
  exact ComputableInPolyTime.binary_mod.comp (hdiv.prod hb)

def coordinate (p : (ℕ × ℕ) × ℕ) : List Bool :=
  Cslib.BitString.lowBits (fieldBits p.1.1) (digit p)

theorem coordinate_polytime : ComputableInPolyTime coordinate digitEncoding encBits := by
  apply ComputableInPolyTime.bitsLow _ digit_polytime
  apply fieldBits_polytime.comp
  unfold digitEncoding
  fun_prop

def nativeGrid (p : ℕ × ℕ) : List (List Bool) :=
  (List.range (outerDim p.1)).map (fun i => coordinate (p, i))

theorem nativeGrid_polytime :
    ComputableInPolyTime nativeGrid (encPair encUnary encNat) (encList encBits) := by
  unfold nativeGrid
  have hd := outerDim_polytime.comp (ComputableInPolyTime.fst encUnary encNat)
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (outerDim p.1))
      (encPair encUnary encNat) (encList encUnary) := by
    fun_prop
  exact ComputableInPolyTime.mapWithInput hL coordinate_polytime

theorem nativeGrid_exact (n : ℕ) (x : Fin (base n ^ outerDim n)) :
    nativeGrid (n, x.val) =
      List.ofFn (fun i => Cslib.BitString.lowBits (fieldBits n)
        ((finFunctionFinEquiv.symm x i : Fin (base n))).val) := by
  apply List.ext_getElem (by simp [nativeGrid])
  intro j hj hj'
  simp only [nativeGrid, List.getElem_map, List.getElem_range, List.getElem_ofFn, coordinate, digit]
  rfl

theorem label_word_exact {k : ℕ} (m : Vector (ZMod 2) (k + 1))
    (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k) (x : Fin (2 ^ k)) :
    Cslib.BitString.lowBits k x.val =
      residueBoolWord (residueEncode m hm hd ((fieldLabel m hm hd).symm x)) := by
  apply Cslib.BitString.lsbValue_injective (by simp [Cslib.BitString.lowBits, residueBoolWord])
  rw [Cslib.BitString.lsbValue_lowBits x.isLt, Cslib.BitString.lsbValue_eq_foldr_bit]
  change x.val = ofBits (residueBoolWord (residueEncode m hm hd ((fieldLabel m hm hd).symm x)))
  rw [fieldLabel_exact, Equiv.apply_symm_apply]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeGrid
