module

public import Papers.LowTotalDegree.BCSHalting.PerfectClassical
public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORNative
import CslibFrontier.Foundations.Data.List.Append
import Mathlib.Tactic

/-! Perfect classical play directly on the signed integer/common-denominator wire
used by the native XOR hardness reduction, including its original question labels. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PerfectClassicalXORWire

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open PerfectClassical ThreePlayerXORNative

local notation "encQuestion" => encPair (encList encNat) encNat
local notation "encQuestions" => encPair encQuestion (encPair encQuestion encQuestion)
local notation "encRow" => encPair encQuestions encIntBin

/-- Encode the actual, structured native question injectively into a binary
natural by adding a high one bit before interpreting its framed wire. -/
def code (q : Question) : ℕ := ofBits (encQuestion q ++ [true])

/-- Question identity is preserved exactly, including trailing zero bits. -/
theorem code_injective : Function.Injective code := by
  intro a b hab
  have h (q : Question) : (code q).bits = encQuestion q ++ [true] := by
    rw [code, bits_ofBits, List.rdropWhile_append]
    rfl
  apply (encQuestion).injective
  exact List.append_cancel_right ((h a).symm.trans ((congrArg Nat.bits hab).trans (h b)))

/-- The injective question labeling does not require unary expansion. -/
theorem code_polyTime : ComputableInPolyTime code encQuestion encNat := by
  have hq : ComputableInPolyTime (fun q : Question => encQuestion q) encQuestion encBits :=
    (id' (encIn := encQuestion)).of_enc_eq (fun _ => rfl)
  exact bitsToNat.comp (bitsAppend hq (const [true]))

/-- Map the original signs to the XOR right-hand side. A negative target sign
requires odd parity, a positive sign requires even parity. -/
def row (r : SignedRow) : XORRow :=
  ⟨code r.1.1, code r.1.2.1, code r.1.2.2, decide (r.2 < 0)⟩

/-- Read only checks of positive mass; zero signed rows impose no equation. -/
def support (W : NormalizedWire) : List XORRow :=
  (W.1.filter fun r => !(decide (r.2 = 0))).map row

/-- The solver on the exact normalized XOR wire. -/
def solve (W : NormalizedWire) : Bool := xorSolve (support W)

/-- This is the original absolute coefficient divided by the common
normalization denominator. -/
noncomputable def weight (W : NormalizedWire) (i : Fin W.1.length) : ℝ :=
  ((W.1.get i).2.natAbs : ℝ) / W.2

/-- The original three players receive their original question objects. -/
def win (r : SignedRow) (a b c : Question → Bool) : Prop :=
  a r.1.1 + b r.1.2.1 + c r.1.2.2 = decide (r.2 < 0)

/-- Turn an answer bit into its original sign. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- The exact original signed predicate is the compiled Boolean parity predicate. -/
theorem win_iff_signed (r : SignedRow) (a b c : Question → Bool) :
    win r a b c ↔
      bitSign (a r.1.1) * bitSign (b r.1.2.1) * bitSign (c r.1.2.2) =
        if 0 ≤ r.2 then 1 else -1 := by
  unfold win
  cases a r.1.1 <;> cases b r.1.2.1 <;> cases c r.1.2.2 <;>
    by_cases h : r.2 < 0 <;>
      norm_num [bitSign, h, not_le.mpr, le_of_not_gt, Bool.add_eq_xor]

/-- The exact original rational-weight wire is accepted by the algorithm iff
a deterministic strategy wins it with certainty. -/
theorem solve_eq_true_iff (W : NormalizedWire) (hD : 0 < W.2) :
    solve W = true ↔
      ∃ a b c : Question → Bool, loss (weight W) (fun i => win (W.1.get i) a b c) = 0 := by
  have hnon (i : Fin W.1.length) : 0 ≤ weight W i := by unfold weight; positivity
  have hpos (i : Fin W.1.length) : 0 < weight W i ↔ (W.1.get i).2 ≠ 0 := by
    rw [weight, div_pos_iff_of_pos_right (by exact_mod_cast hD), Nat.cast_pos, Int.natAbs_pos]
  have hm (r : SignedRow) : r ∈ W.1 → r.2 ≠ 0 → row r ∈ support W := by
    intro hr hz
    exact List.mem_map.mpr ⟨r, by simpa [hz] using hr, rfl⟩
  rw [solve, xorSolve, XORSAT.solve_eq_true_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    let s := xorProject z
    refine ⟨s.first ∘ code, s.second ∘ code, s.third ∘ code,
      (loss_eq_zero_iff _ hnon _).mpr ?_⟩
    intro i hi
    have hcheck := (xorSystem_holds _ z).mp hz _ (hm _ (List.get_mem _ _) ((hpos i).mp hi))
    exact hcheck
  · rintro ⟨a, b, c, h⟩
    let d : ℕ → Question := Function.invFun code
    have hd (q : Question) : d (code q) = q := Function.leftInverse_invFun code_injective q
    let s : XORReplies := ⟨a ∘ d, b ∘ d, c ∘ d⟩
    refine ⟨xorMerge s, (xorSystem_holds _ _).mpr ?_⟩
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hr' : r ∈ W.1 ∧ r.2 ≠ 0 := by simpa using hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr'.1
    rw [xorProject_merge]
    simpa [xorWin, row, s, hd, win] using (loss_eq_zero_iff _ hnon _).mp h i
      ((hpos i).mpr hr'.2)

/-- The parser, support filter, question labeling, role tagging and Gaussian
elimination are all native polynomial-time on the actual signed wire. -/
theorem solve_polyTime :
    ComputableInPolyTime solve (encPair (encList encRow) encNat) encBool := by
  have hrow : ComputableInPolyTime row encRow encXORRow := by
    unfold row
    have hcode := code_polyTime
    have hbit := intBin_isNeg
    fun_prop
  have hfilter : ComputableInPolyTime (fun r : SignedRow => !(decide (r.2 = 0))) encRow encBool :=
    bool_not.comp (intBin_isZero.comp (snd _ _))
  have hsupp : ComputableInPolyTime support (encPair (encList encRow) encNat) (encList encXORRow) :=
    ((map hrow).comp (filter hfilter)).comp (fst _ _)
  exact xor_solver_polyTime.comp hsupp

/-- The actual native reduction output also admits this polynomial-time
perfect-classical decision end to end, with its fixed repetition and kernel. -/
theorem solve_normalizedWire_polyTime (k : ℕ) (kernel : List KernelRow) :
    ComputableInPolyTime (fun l => solve (normalizedWire k kernel l))
      (encList (encPair encNat (encPair encNat (encPair encNat encNat)))) encBool :=
  solve_polyTime.comp (normalizedWire_polytime k kernel)

end Papers.LowTotalDegree.BCSHalting.PerfectClassicalXORWire
