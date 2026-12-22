import NativeRootMassArithmetic
import NativeEmissionWeights

set_option maxHeartbeats 430000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSimpArgs false

/-! Signed occurrence mass directly on the five compact native word arrays.
The denominator for each branch is independent of the individual word. -/

namespace HaltingLCS.NativeRootMassArithmetic

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeLiteralFiveEmission
open HaltingLCS.NativeCoefficientRows (Row)

abbrev Words := List WireWord
abbrev WordBranches := Words × Words × Words × Words × Words

def encWords : Words ↪ List Bool := encList encWord
def encBranches : WordBranches ↪ List Bool :=
  encPair encWords (encPair encWords (encPair encWords (encPair encWords encWords)))

def branches (L : Layout) (q : Bundle) : WordBranches :=
  (relBranch q, tableBranch L q, commBranch L q, mulBranch L q, permBranch L q)

theorem branches_polytime (L : Layout) :
    ComputableInPolyTime (branches L) encBundle encBranches :=
  relBranch_polytime.prod ((tableBranch_polytime L).prod ((commBranch_polytime L).prod
    ((mulBranch_polytime L).prod (permBranch_polytime L))))

abbrev BranchInput := Words × Letter
def encBranchInput : BranchInput ↪ List Bool := encPair encWords encLetter

def branchFraction (p : BranchInput) : Fraction :=
  (p.1.flatten.count p.2, 5*p.1.length)

theorem branchFraction_polytime :
    ComputableInPolyTime branchFraction encBranchInput encFrac := by
  have hw := fst encWords encLetter
  have hL : ComputableInPolyTime (fun p : BranchInput => p.1.flatten)
      encBranchInput encWord := (flatten encLetter).comp hw
  have hc : ComputableInPolyTime (fun p : BranchInput => p.1.flatten.count p.2)
      encBranchInput encUnary := countWithInput hL (snd encWords encLetter)
  have hd : ComputableInPolyTime (fun p : BranchInput => 5*p.1.length)
      encBranchInput encNat :=
    binary_mul' (const 5) ((unary_to_binary.comp (length_list encWord)).comp hw)
  exact (unary_to_binary.comp hc).prod hd

theorem branchFraction_pos {p : BranchInput} (hp : 0 < p.1.length) :
    0 < (branchFraction p).2 := Nat.mul_pos (by decide) hp

private theorem countFlatten (letters : Words) (a : Letter) (d : ℚ) :
    (letters.map (fun w => (w.count a : ℚ) / d)).sum = (letters.flatten.count a : ℚ) / d := by
  induction letters with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.flatten_cons, List.count_append,
      Nat.cast_add, add_div]

theorem branchFraction_exact (p : BranchInput) :
    value (branchFraction p) =
      ((weighted p.1).map (fun w => rationalWeight w * (w.1.count p.2 : ℚ))).sum := by
  simp only [value, branchFraction, weighted, List.map_map, Function.comp_def, rationalWeight,
    Nat.cast_one, one_div_mul_eq_div]
  exact (countFlatten p.1 p.2 _).symm

abbrev OccurrenceInput := WordBranches × Letter
def encOccurrenceInput : OccurrenceInput ↪ List Bool := encPair encBranches encLetter

def branchFractions (p : OccurrenceInput) : Five :=
  (branchFraction (p.1.1,p.2), branchFraction (p.1.2.1,p.2),
    branchFraction (p.1.2.2.1,p.2), branchFraction (p.1.2.2.2.1,p.2),
    branchFraction (p.1.2.2.2.2,p.2))

attribute [local irreducible] branchFraction

theorem branchFractions_polytime :
    ComputableInPolyTime branchFractions encOccurrenceInput encFive := by
  have h := fst encBranches encLetter
  have hd := snd encBranches encLetter
  have a := branchFraction_polytime.comp (h.fst'.prod hd)
  have b := branchFraction_polytime.comp (h.snd'.fst'.prod hd)
  have c := branchFraction_polytime.comp (h.snd'.snd'.fst'.prod hd)
  have d := branchFraction_polytime.comp (h.snd'.snd'.snd'.fst'.prod hd)
  have e := branchFraction_polytime.comp (h.snd'.snd'.snd'.snd'.prod hd)
  exact a.prod (b.prod (c.prod (d.prod e)))

def signedMass (p : OccurrenceInput) : Fraction := fiveSum (branchFractions p)

theorem signedMass_polytime :
    ComputableInPolyTime signedMass encOccurrenceInput encFrac :=
  fiveSum_polytime.comp branchFractions_polytime

theorem signedMass_exact (L : Layout) (q : Bundle) (a : Letter)
    (h₁ : 0 < (relBranch q).length) (h₂ : 0 < (tableBranch L q).length)
    (h₃ : 0 < (commBranch L q).length) (h₄ : 0 < (mulBranch L q).length)
    (h₅ : 0 < (permBranch L q).length) :
    value (signedMass (branches L q,a)) =
      ((emitFive L q).map (fun w => rationalWeight w * (w.1.count a : ℚ))).sum := by
  rw [signedMass, fiveSum_exact _ (branchFraction_pos h₁) (branchFraction_pos h₂)
    (branchFraction_pos h₃) (branchFraction_pos h₄) (branchFraction_pos h₅)]
  simp only [branchFractions, branches, branchFraction_exact, emitFive, List.map_append,
    List.sum_append]

end HaltingLCS.NativeRootMassArithmetic

#print axioms HaltingLCS.NativeRootMassArithmetic.branchFraction_polytime
#print axioms HaltingLCS.NativeRootMassArithmetic.branchFraction_exact
#print axioms HaltingLCS.NativeRootMassArithmetic.signedMass_polytime
#print axioms HaltingLCS.NativeRootMassArithmetic.signedMass_exact
