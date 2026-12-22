module

public import Papers.LowTotalDegree.ProjectionPCPCurveRoot
public import Papers.LowTotalDegree.ProjectionPCPCurveRestriction
public import Mathlib.InformationTheory.Hamming
public import CslibFrontier.Foundations.Data.Code.Hadamard
import Mathlib.Tactic

/-! Hamming separation for the actual punctured curve and repeated-input tests
of Halting-LCS.tex §3. All distances here are integer counts. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelViews

open Finset Polynomial ProjectionPCPCurves ProjectionPCPCurveRoot Cslib
open scoped BigOperators

variable {F : Type} {B : Type*} [Field F] [Fintype B]

/-- Integer Hamming count of the list that concatenates one binary code block
per punctured-curve parameter. Distinct parameters are separate slots even
when the curve visits the same table location more than once. -/
def encodedMismatch (enc : F → B → Bool) (s : Finset F) (P Q : F[X]) : ℕ :=
  ∑ t ∈ s, hammingDist (enc (P.eval t)) (enc (Q.eval t))

theorem twice_encodedMismatch [DecidableEq F] (enc : F → B → Bool)
    (henc : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    (s : Finset F) (P Q : F[X]) :
    2 * encodedMismatch enc s P Q =
      (s.filter fun t => P.eval t ≠ Q.eval t).card * Fintype.card B := by
  rw [encodedMismatch, Finset.mul_sum]
  calc
    _ = ∑ t ∈ s, (if P.eval t ≠ Q.eval t then Fintype.card B else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : P.eval t = Q.eval t
      · simp [h]
      · rw [ite_eq_left h]
        exact henc _ _ h
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

/-- Distinct degree-bounded answers are separated on a quarter of the proof
bits whenever at least twice their degree many parameters are read. -/
theorem quarter_separation (enc : F → B → Bool)
    (henc : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    (s : Finset F) (P Q : F[X]) (d : ℕ) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hs : 2 * d ≤ s.card) (hne : P ≠ Q) :
    s.card * Fintype.card B ≤ 4 * encodedMismatch enc s P Q := by
  classical
  rw [show 4 = 2 * 2 by decide, Nat.mul_assoc, twice_encodedMismatch enc henc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (card_twice_eval_disagreements_ge s P Q d hne hP hQ hs)

omit [Field F] in
/-- An injective fixed-length code for field coordinates, followed by the
Hadamard encoding, satisfies the half-distance premise. -/
theorem hadamard_half_distance {b : Type*} [Fintype b] [DecidableEq b]
    (coordinates : F ↪ (b → Bool)) (x y : F) (hxy : x ≠ y) :
    2 * hammingDist (BitString.hadamardCode (coordinates x))
        (BitString.hadamardCode (coordinates y)) = Fintype.card (b → Bool) := by
  simpa [Fintype.card_fun] using
    (BitString.two_mul_hammingDist_hadamardCode (coordinates.injective.ne hxy))

omit [Field F] in
/-- A nearest Hadamard decode different from the symbol in a legal line
costs at least a quarter of the read block. Used before the classical
line-decoding theorem, and valid even with ties. -/
theorem nearest_decode_quarter (enc : F → B → Bool)
    (henc : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    (read : B → Bool) (nearest target : F)
    (hnear : hammingDist read (enc nearest) ≤ hammingDist read (enc target))
    (hne : nearest ≠ target) :
    Fintype.card B ≤ 4 * hammingDist read (enc target) := by
  have ht := hammingDist_triangle (enc nearest) read (enc target)
  rw [hammingDist_comm (enc nearest) read] at ht
  have h := henc nearest target hne
  omega

/-- Failure of any node predicate by the corrected polynomial forces the
same quarter-distance from every polynomial obeying that predicate. -/
theorem failed_nodes_quarter (enc : F → B → Bool)
    (henc : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    (s : Finset F) (P Q : F[X]) (d : ℕ) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hs : 2 * d ≤ s.card) {p : ℕ} (nodes : Fin p → F)
    (legal : (Fin p → F) → Prop) (hbad : ¬legal (fun a => P.eval (nodes a)))
    (hgood : legal (fun a => Q.eval (nodes a))) :
    s.card * Fintype.card B ≤ 4 * encodedMismatch enc s P Q := by
  apply quarter_separation enc henc s P Q d hP hQ hs
  rintro rfl
  exact hbad hgood

/-- For the linking test, the input bit is repeated exactly once per read
proof bit. A legal candidate uses the bit obtained from its polynomial
at the prescribed parameter. If the corrected polynomial gives the wrong
input bit, every legal candidate disagrees on at least an eighth of all
slots, including both halves of the view. -/
theorem repeated_input_eighth (enc : F → B → Bool)
    (henc : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    (s : Finset F) (P Q : F[X]) (d : ℕ) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hs : 2 * d ≤ s.card) (t : F) (lambda : F → Bool) (x : Bool)
    (hbad : x ≠ lambda (P.eval t)) :
    2 * (s.card * Fintype.card B) ≤
      8 * (encodedMismatch enc s P Q +
        if x = lambda (Q.eval t) then 0 else s.card * Fintype.card B) := by
  split_ifs with hlink
  · have hne : P ≠ Q := by
      rintro rfl
      exact hbad hlink
    have h := quarter_separation enc henc s P Q d hP hQ hs hne
    omega
  · omega

/-- The explicit field-size arm provides the needed distance room for all
requested lists. This is the manuscript's 8(L+1)(d+1) arm, independent of
the second arm used by classical line decoding. -/
theorem field_size_room (q l L d : ℕ)
    (hl : l ≤ L) (hq : 8 * (L + 1) * (d + 1) ≤ q) :
    2 * (d * l) ≤ q - l := by
  have h₁ : l * (2 * d + 1) ≤ L * (2 * d + 1) := Nat.mul_le_mul_right _ hl
  have h₂ : L * (2 * d + 1) ≤ 8 * (L + 1) * (d + 1) := by nlinarith
  have h := h₁.trans (h₂.trans hq)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_comm l d] at h
  omega

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelViews
