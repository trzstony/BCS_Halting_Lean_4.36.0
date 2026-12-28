import NativeCVYInventory
import NativeRevisionTracialLineInventory

/-! Native CVY packet production from the original size and weighted
pointed occurrences. No line list, field table, comparison columns, or
packet masses are supplied. The input locations are the outer grid
labels, in the original input-bit order. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option exponentiation.threshold 2048

namespace HaltingLCS.NativeRevisionTracialCVYInventory

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.Tuple
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode (PointWords pointWordsEncoding)
open HaltingLCS.NativeCVYLines
open HaltingLCS.NativeCVYDrawOccurrences (Counts encCounts PointMass encPointMass Occurrence encOccurrence)
open HaltingLCS.NativeCVYExposureGeometry

def modulusWord (n : ℕ) : List Bool := (NativeRevisionTracialFieldSetup.Bit.modulus n).getD []
theorem modulusWord_polytime : ComputableInPolyTime modulusWord encUnary encBits :=
  optionGetDWithInput NativeRevisionTracialFieldSetup.Bit.modulus_polytime (const [])

def profile (p : ℕ × Bool) : Profile :=
  ((manuscriptBudget p.1,NativeRevisionTracialFieldSetup.Bit.width p.1,manuscriptDim p),modulusWord p.1)

theorem profile_polytime : ComputableInPolyTime profile encManuscriptInput encProfile := by
  have hn := fst encUnary encBool
  exact ((manuscriptBudget_polytime.comp hn).prod
    ((NativeRevisionTracialFieldSetup.Bit.width_polytime.comp hn).prod manuscriptDim_polytime)).prod
    (modulusWord_polytime.comp hn)

def side (p : ℕ × Bool) : Side := (ordinaryLines (profile p),ambient (profile p))

theorem side_polytime : ComputableInPolyTime side encManuscriptInput encSide :=
  (ordinaryLines_polytime.prod payload_polytime.snd').comp profile_polytime

abbrev LocationInput := ℕ × List PointWords
def encLocationInput : LocationInput ↪ List Bool := encPair encUnary (encList pointWordsEncoding)

def geometry (p : LocationInput) : Geom :=
  let x := (p.1,false)
  let y := (p.1,true)
  ((((NativeRevisionTracialFieldSetup.Bit.width p.1,modulusWord p.1),manuscriptDim y),scalars (profile y)),
    (side x,side y,p.2))

section GeometryExecutable
attribute [local irreducible] NativeRevisionTracialFieldSetup.Bit.width modulusWord manuscriptDim profile side
set_option maxHeartbeats 1500000 in
theorem geometry_polytime : ComputableInPolyTime geometry encLocationInput encGeom := by
  have n := fst encUnary (encList pointWordsEncoding)
  have loc := snd encUnary (encList pointWordsEncoding)
  have x := n.prod (const (encOut := encBool) false)
  have y := n.prod (const (encOut := encBool) true)
  have w := (NativeRevisionTracialFieldSetup.Bit.width_polytime.comp n).prod (modulusWord_polytime.comp n)
  have sc := payload_polytime.fst'.snd'.comp (profile_polytime.comp y)
  exact ((w.prod (manuscriptDim_polytime.comp y)).prod sc).prod
    ((side_polytime.comp x).prod ((side_polytime.comp y).prod loc))

end GeometryExecutable

open Papers.LowTotalDegree.BCSHalting.CVY
open NativeRevisionTracialFieldSetup NativeRevisionTracialLineInventory

theorem scalarWidth_admitted (n : ℕ) :
    2^(Bit.width n * (manuscriptDim (n,true)+3)) ≤ NativeCVYInventory.maskBudget n := by
  have hw : Bit.width n ≤ manuscriptFieldBits n := Bit.width_le_old n
  exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hw)).trans
    (NativeCVYInventory.scalarWidth_admitted n)

end HaltingLCS.NativeRevisionTracialCVYInventory
#print axioms HaltingLCS.NativeRevisionTracialCVYInventory.geometry_polytime
