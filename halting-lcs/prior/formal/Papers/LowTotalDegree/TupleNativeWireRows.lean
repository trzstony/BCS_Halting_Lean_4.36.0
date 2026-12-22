module

public import Papers.LowTotalDegree.TupleNativeBinaryFieldSetup
public import Papers.LowTotalDegree.TupleComposedBinaryWire
import Mathlib.Tactic

/-! Native, fixed-length parsing of the verifier's actual flat row-major
coefficient packets. Wire tags and payloads use genuine Boolean tapes. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

def nativeBoolPacket (word : List (ZMod 2)) : List Bool := word.map nativeFieldBit

@[simp] theorem nativeBoolPacket_length (word : List (ZMod 2)) :
    (nativeBoolPacket word).length = word.length := by simp [nativeBoolPacket]

@[simp] theorem nativeBoolPacket_append (a b : List (ZMod 2)) :
    nativeBoolPacket (a ++ b) = nativeBoolPacket a ++ nativeBoolPacket b := by
  simp [nativeBoolPacket]

abbrev NativeRowsInput := (ℕ × ℕ) × List Bool

def nativeRowsEncoding : NativeRowsInput ↪ List Bool :=
  encPair (encPair encUnary encUnary) encBits

/-- Check the exact payload width first. Once it passes, the fixed rows can
be read without padding; otherwise the parser returns none. -/
def nativeParseRows (p : NativeRowsInput) : Option (List (List Bool)) :=
  if p.2.length = p.1.1 * p.1.2 then some (Cslib.BitString.listRows p.1.1 p.1.2 p.2)
  else none

theorem nativeParseRows_polytime :
    ComputableInPolyTime nativeParseRows nativeRowsEncoding (encOption (encList encBits)) := by
  have hcheck : ComputableInPolyTime (fun p : NativeRowsInput => p.2.length == p.1.1 * p.1.2)
      nativeRowsEncoding encBool := by unfold nativeRowsEncoding; fun_prop
  have hn : ComputableInPolyTime (fun p : NativeRowsInput => p.1.1)
      nativeRowsEncoding encUnary := by unfold nativeRowsEncoding; fun_prop
  have he : ComputableInPolyTime (fun p : NativeRowsInput => p.1.2)
      nativeRowsEncoding encUnary := by unfold nativeRowsEncoding; fun_prop
  have hw : ComputableInPolyTime (fun p : NativeRowsInput => p.2)
      nativeRowsEncoding encBits := by unfold nativeRowsEncoding; fun_prop
  have hr := ComputableInPolyTime.bitsRowsWithInput hn he hw
  have h := hcheck.ite ((ComputableInPolyTime.optionSome (encList encBits)).comp hr)
    (ComputableInPolyTime.const none)
  refine h.of_enc_eq (fun p => ?_)
  simp only [nativeParseRows, Function.comp_apply, beq_eq_decide, decide_eq_true_eq]

/-- Each native row has exactly the original serialized coefficient values,
in order, for arbitrary widths, including zero. -/
theorem nativeListRows_coefficientPacket {n e : ℕ} (v : Fin n → Vector (ZMod 2) e) :
    Cslib.BitString.listRows n e (nativeBoolPacket (binaryCoefficientPacket v)) =
      List.ofFn (fun i => residueBoolWord (v i)) := by
  simp only [nativeBoolPacket, binaryCoefficientPacket, List.map_ofFn,
    Cslib.BitString.listRows_ofFn, residueBoolWord]
  congr 1
  funext i
  congr 1
  funext j
  change nativeFieldBit ((v (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1).get
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = decide ((v i).get j = 1)
  rw [Equiv.symm_apply_apply]
  rfl

theorem nativeParseRows_encode {n e : ℕ} (v : Fin n → Vector (ZMod 2) e) :
    nativeParseRows ((n,e),nativeBoolPacket (binaryCoefficientPacket v)) =
      some (List.ofFn (fun i => residueBoolWord (v i))) := by
  simp [nativeParseRows, nativeListRows_coefficientPacket]

/-- Commutativity of the exact parser square on every flat payload, including
bad lengths, rather than just successful round trips. -/
theorem nativeParseRows_compatible (n e : ℕ) (word : List (ZMod 2)) :
    nativeParseRows ((n,e),nativeBoolPacket word) =
      (parseBinaryCoefficientPacket n e word).map
        (fun f => List.ofFn (fun i => residueBoolWord (f i))) := by
  by_cases hlength : word.length = n * e
  · let f : Fin (n * e) → ZMod 2 := fun i => word[i.val]'(by rw [hlength]; exact i.isLt)
    have hp : parseBinaryFixed (n * e) word = some f := by
      simp [parseBinaryFixed, hlength, f]
    have hpack : word = binaryCoefficientPacket (unpackBinaryCoefficients f) :=
      (parseBinaryCoefficientPacket_eq_some_iff _ _).mp (by simp [parseBinaryCoefficientPacket, hp])
    rw [hpack, nativeParseRows_encode, parseBinaryCoefficientPacket_encode, Option.map_some]
  · simp [nativeParseRows, parseBinaryCoefficientPacket, parseBinaryFixed, hlength]

end Papers.LowTotalDegree.Tuple
