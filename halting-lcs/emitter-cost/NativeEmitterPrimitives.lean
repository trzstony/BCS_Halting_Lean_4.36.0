import ExplicitCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Tactic

/-! Native deterministic multi-tape certificates for the explicit halting
compiler's ceiling division, capped row replication, and fixed-length
incidence enumeration. All variable-sized arithmetic weights are binary.
Only indices bounded by the explicit row count use unary counters. -/

namespace HaltingLCS.NativeEmitterPrimitives

open Turing.MultiTapeTM
open ComputableInPolyTime
open ExplicitCompiler

abbrev CopyInput := ℕ × (ℕ × ℕ)
abbrev copyInputEncoding : CopyInput ↪ List Bool := encPair encUnary (encPair encNat encNat)

def binaryCopies (p : CopyInput) : ℕ := copies p.1 ⟨p.2.1, p.2.2⟩

theorem binaryCopies_polytime : ComputableInPolyTime binaryCopies copyInputEncoding encNat := by
  have hn := unary_to_binary.comp (fst encUnary (encPair encNat encNat))
  have hp := (fst encNat encNat).comp (snd encUnary (encPair encNat encNat))
  have hq := (snd encNat encNat).comp (snd encUnary (encPair encNat encNat))
  change ComputableInPolyTime (fun p : CopyInput =>
    (p.1 * p.2.1 + p.2.2 - 1) / p.2.2) copyInputEncoding encNat
  exact binary_div' (binary_sub' (binary_add' (binary_mul' hn hp) hq) (const 1)) hq

/-- On malformed binary input the cap keeps the machine's explicit output
polynomial. For a probability numerator no greater than its positive
denominator, the cap is inert. -/
def boundedCopies (p : CopyInput) : ℕ := min p.1 (binaryCopies p)

theorem boundedCopies_polytime : ComputableInPolyTime boundedCopies copyInputEncoding encUnary :=
  binary_min_unary' (fst encUnary (encPair encNat encNat)) binaryCopies_polytime

theorem boundedCopies_eq_of_prob (p : CopyInput) (hd : 0 < p.2.2) (hp : p.2.1 ≤ p.2.2) :
    boundedCopies p = binaryCopies p := by
  unfold boundedCopies binaryCopies copies
  apply min_eq_right
  apply (ceilDiv_le_iff hd).2
  simpa only [Nat.mul_comm p.2.2 p.1] using Nat.mul_le_mul_left p.1 hp

/-- Each literal tuple is generated in the same order as ExplicitCompiler.
The exponent k is fixed at program-construction time, not read as part
of the input. -/
theorem tuples_polytime (k : ℕ) :
    ComputableInPolyTime (fun m => tuples m k) encUnary (encList (encList encUnary)) := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    change ComputableInPolyTime (fun m : ℕ =>
      (List.range m).flatMap fun i => (tuples m k).map (i :: ·)) encUnary (encList (encList encUnary))
    apply flatMapWithInput range
    exact mapWith (cons encUnary) (snd encUnary encUnary) (ih.comp (fst encUnary encUnary))

variable {α : Type} (encA : α ↪ List Bool)

abbrev WeightedInputEncoding (enc : α ↪ List Bool) : List (α × (ℕ × ℕ)) ↪ List Bool :=
  encList (encPair enc (encPair encNat encNat))

def uniformizeCapped (rows : List (α × (ℕ × ℕ))) : List α :=
  rows.flatMap fun a => List.replicate (boundedCopies (rows.length, a.2)) a.1

/-- A full polynomial-time machine theorem for the weighted-row
uniformization pass, not merely a bound on its output length. -/
theorem uniformizeCapped_polytime :
    ComputableInPolyTime (uniformizeCapped (α := α))
      (WeightedInputEncoding encA) (encList encA) := by
  apply flatMapWithInput (ComputableInPolyTime.id' (encIn := WeightedInputEncoding encA))
  let ec := encPair encA (encPair encNat encNat)
  let er := WeightedInputEncoding encA
  have hlen := (length_list ec).comp (fst er ec)
  have hp := (snd encA (encPair encNat encNat)).comp (snd er ec)
  have hv := (fst encA (encPair encNat encNat)).comp (snd er ec)
  exact replicate (boundedCopies_polytime.comp (hlen.prod hp)) hv

theorem uniformizeCapped_eq (rows : List (α × (ℕ × ℕ)))
    (hp : ∀ a ∈ rows, 0 < a.2.2 ∧ a.2.1 ≤ a.2.2) :
    uniformizeCapped rows =
      uniformize (rows.map fun a => (a.1, ⟨a.2.1, a.2.2⟩)) := by
  unfold uniformizeCapped uniformize
  simp only [List.length_map, List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a ha
  rw [boundedCopies_eq_of_prob _ (hp a ha).1 (hp a ha).2]
  rfl

end HaltingLCS.NativeEmitterPrimitives

#print axioms HaltingLCS.NativeEmitterPrimitives.binaryCopies_polytime
#print axioms HaltingLCS.NativeEmitterPrimitives.boundedCopies_eq_of_prob
#print axioms HaltingLCS.NativeEmitterPrimitives.tuples_polytime
#print axioms HaltingLCS.NativeEmitterPrimitives.uniformizeCapped_polytime
#print axioms HaltingLCS.NativeEmitterPrimitives.uniformizeCapped_eq
