import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

set_option autoImplicit false
namespace HaltingLCS.NativeTableInterpreterCodec
open Turing.MultiTapeTM ComputableInPolyTime

def pack (w : List Bool) : ℕ := ofBits (w ++ [true])
def unpack (n : ℕ) : List Bool := n.bits.take (n.bits.length - 1)

theorem unpack_pack (w : List Bool) : unpack (pack w) = w := by
  simp [unpack, pack, bits_ofBits, List.rdropWhile]

theorem pack_polytime : ComputableInPolyTime pack encBits encNat :=
  bitsToNat.comp (bitsAppend (of_eq fun _ => rfl) (const [true]))

end HaltingLCS.NativeTableInterpreterCodec
