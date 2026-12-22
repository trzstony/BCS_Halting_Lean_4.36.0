import NativeCVYExposureGeometry

/-! Native CVY packet production from the original size and weighted
pointed occurrences. No line list, field table, comparison columns, or
packet masses are supplied. The input locations are the outer grid
labels, in the original input-bit order. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option exponentiation.threshold 2048

namespace HaltingLCS.NativeCVYInventory

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.Tuple
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode (PointWords pointWordsEncoding)
open HaltingLCS.NativeCVYLines
open HaltingLCS.NativeCVYDrawOccurrences (Counts encCounts PointMass encPointMass Occurrence encOccurrence)
open HaltingLCS.NativeCVYExposureGeometry

def modulusWord (n : ℕ) : List Bool := (manuscriptFieldWord n).getD []
theorem modulusWord_polytime : ComputableInPolyTime modulusWord encUnary encBits :=
  optionGetDWithInput manuscriptFieldWord_polytime (const [])

def profile (p : ℕ × Bool) : Profile :=
  ((manuscriptBudget p.1,manuscriptFieldBits p.1,manuscriptDim p),modulusWord p.1)

theorem profile_polytime : ComputableInPolyTime profile encManuscriptInput encProfile := by
  have hn := fst encUnary encBool
  exact ((manuscriptBudget_polytime.comp hn).prod
    ((manuscriptFieldBits_polytime.comp hn).prod manuscriptDim_polytime)).prod
    (modulusWord_polytime.comp hn)

def side (p : ℕ × Bool) : Side := (ordinaryLines (profile p),ambient (profile p))

theorem side_polytime : ComputableInPolyTime side encManuscriptInput encSide :=
  (ordinaryLines_polytime.prod payload_polytime.snd').comp profile_polytime

abbrev LocationInput := ℕ × List PointWords
def encLocationInput : LocationInput ↪ List Bool := encPair encUnary (encList pointWordsEncoding)

def geometry (p : LocationInput) : Geom :=
  let x := (p.1,false)
  let y := (p.1,true)
  ((((manuscriptFieldBits p.1,modulusWord p.1),manuscriptDim y),scalars (profile y)),
    (side x,side y,p.2))

theorem geometry_polytime : ComputableInPolyTime geometry encLocationInput encGeom := by
  have n := fst encUnary (encList pointWordsEncoding)
  have loc := snd encUnary (encList pointWordsEncoding)
  have x := n.prod (const (encOut := encBool) false)
  have y := n.prod (const (encOut := encBool) true)
  have w := (manuscriptFieldBits_polytime.comp n).prod (modulusWord_polytime.comp n)
  have sc := payload_polytime.fst'.snd'.comp (profile_polytime.comp y)
  exact ((w.prod (manuscriptDim_polytime.comp y)).prod sc).prod
    ((side_polytime.comp x).prod ((side_polytime.comp y).prod loc))

def countsOf (g : Geom) : Counts :=
  ((outerSide g).1.length,(outerSide g).2.length,
    (innerSide g).1.length,(innerSide g).2.length,(fieldWords g).length)

theorem countsOf_polytime : ComputableInPolyTime countsOf encGeom encCounts := by
  have g : ComputableInPolyTime (id : Geom → Geom) encGeom encGeom := id'
  have o := g.snd'.fst'
  have i := g.snd'.snd'.fst'
  have q := (length_list encBits).comp g.fst'.snd'
  exact ((length_list pairEncoding).comp o.fst').prod (((length_list pointWordsEncoding).comp o.snd').prod
    (((length_list pairEncoding).comp i.fst').prod (((length_list pointWordsEncoding).comp i.snd').prod q)))

def maskBudget (n : ℕ) : ℕ := (nativeLayoutFieldBudget (manuscriptBudget n))^4

theorem maskBudget_polytime : ComputableInPolyTime maskBudget encUnary encUnary :=
  (unary_pow 4).comp (unary_mul' (const 25600) (unary_add' manuscriptBudget_polytime (const 1)))

theorem scalarWidth_admitted (n : ℕ) :
    2 ^ (manuscriptFieldBits n * (manuscriptDim (n,true)+3)) ≤ maskBudget n := by
  let B := nativeLayoutFieldBudget (manuscriptBudget n)
  let k := manuscriptFieldBits n
  let s := manuscriptDim (n,true)
  have hq : 2^k ≤ B := manuscriptScalarBudget_admits (n,true)
  have hp : 2^(k*s) ≤ B := manuscriptBudget_admits (n,true)
  change 2^(k*(s+3)) ≤ B^4
  calc
    2^(k*(s+3)) = 2^(k*s) * (2^k)^3 := by simp only [Nat.mul_add, pow_add, pow_mul]
    _ ≤ B * B^3 := Nat.mul_le_mul hp (Nat.pow_le_pow_left hq _)
    _ = B^4 := (pow_succ' B 3).symm


end HaltingLCS.NativeCVYInventory

#print axioms HaltingLCS.NativeCVYInventory.geometry_polytime
#print axioms HaltingLCS.NativeCVYInventory.scalarWidth_admitted
