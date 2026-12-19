module

public import Papers.LowTotalDegree.BCSHalting.RecoveryOrderedBLR
public import Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler
import Mathlib.Tactic

/-! The block decoder's trace vectors have exactly the verifier's (r,w) names. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryBLRIndex

open Matrix RecoveryPuncturedDesign LocalVerifierSampler

variable (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]

def indexEquiv : Point (Fin 2) F ≃ Index F :=
  (finTwoArrowEquiv F).subtypeEquiv fun x => by
    constructor
    · intro h he
      apply h
      exact (finTwoArrowEquiv F).injective he
    · intro h he
      exact h (congrArg (finTwoArrowEquiv F) he)

def pairEquiv : OrderedPair (Fin 2) F ≃ DistinctPair F :=
  ((indexEquiv F).prodCongr (indexEquiv F)).subtypeEquiv fun p => by
    exact not_congr (indexEquiv F).injective.eq_iff.symm

omit [Fintype F] [Algebra (ZMod 2) F] in
@[simp] theorem indexEquiv_val (p : Point (Fin 2) F) :
    (indexEquiv F p).val = (p.val 0, p.val 1) := rfl

omit [Fintype F] in
theorem entry_eq [CharP F 2] (p : OrderedPair (Fin 2) F) (i : Fin 3) :
    indexEquiv F (RecoveryPuncturedDesign.entry p i) =
      LocalVerifierSampler.entry (pairEquiv F p) i := by
  fin_cases i <;> rfl

omit [Fintype F] in
theorem traceWord_eq (a : Fin 2 → F) (x : Point (Fin 2) F) :
    traceWord a x = Algebra.trace (ZMod 2) F
      ((indexEquiv F x).val.1 * a 0 + (indexEquiv F x).val.2 * a 1) := by
  simp only [traceWord, dotProduct, Fin.sum_univ_two, indexEquiv_val, mul_comm]

end Papers.LowTotalDegree.BCSHalting.RecoveryBLRIndex
