import DesignatedCorner
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Framed numbered tile palette, in north/south/east/west order and with one
literal designated bit per row. -/

namespace HaltingLCS.NativePaletteEncoding

open Turing.MultiTapeTM

abbrev Colors := ℕ × ℕ × ℕ × ℕ
abbrev TileRow := Colors × Bool

def encColors : Colors ↪ List Bool := encPair encNat (encPair encNat (encPair encNat encNat))
def encTileRow : TileRow ↪ List Bool := encPair encColors encBool

end HaltingLCS.NativePaletteEncoding
