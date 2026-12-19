module

public import Papers.LowTotalDegree.TupleNativeSourceBitRead
import Mathlib.Tactic

/-! Source wire indices use little-endian binary data, but the native circuit
uses unary indices. Decode with a public unary cap so that a malformed
oversized binary number cannot force exponential intermediate output. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

def nativeSourceNatRead (p : ℕ × List Bool) : Option ℕ :=
  (nativeSourceBitRead p.2).map
    (fun bits => Cslib.BitString.boundedBinaryValue p.1 bits.reverse)

theorem nativeSourceNatRead_polytime :
    ComputableInPolyTime nativeSourceNatRead (encPair encUnary encBits) (encOption encUnary) := by
  let input := encPair encUnary encBits
  have hc : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
      (encPair input encBits) encUnary := by unfold input; fun_prop
  have hw := ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.snd input encBits)
  have hf := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hc hw
  exact (nativeSourceBitRead_polytime.comp (ComputableInPolyTime.snd encUnary encBits)
    ).optionMapWithInput hf

theorem nativeSourceNatRead_exact (cap n : ℕ) :
    nativeSourceNatRead (cap, nativeSourceBitList n.bits) = some (min cap n) := by
  rw [nativeSourceNatRead, nativeSourceBitRead_exact, Option.map_some,
    Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.binaryValue_reverse_bits]

theorem nativeSourceNatRead_exact_of_le {cap n : ℕ} (hn : n ≤ cap) :
    nativeSourceNatRead (cap, nativeSourceBitList n.bits) = some n := by
  rw [nativeSourceNatRead_exact, Nat.min_eq_right hn]

end Papers.LowTotalDegree.Tuple
