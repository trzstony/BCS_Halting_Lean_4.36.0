module

public import Papers.LowTotalDegree.TupleNativeSeededQuestions
public import CslibFrontier.Computability.Probabilistic.Sampling
import Mathlib.Tactic

/-! Implement the initial phase by a strict fair-coin multitape machine.
The output available to the players contains only the two question words. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram Cslib Cslib.Probability

def nativeQuestionCoinCount (p : NativeQuestionLayout) : ℕ :=
  let h := p.1.2.1.1 + p.1.2.1.2
  let e := fieldExponent h p.1.2.1.2
  3 + (p.1.1 + (h*e + h*e))

theorem nativeQuestionCoinCount_polytime :
    ComputableInPolyTime nativeQuestionCoinCount nativeQuestionLayoutEncoding encUnary := by
  have hk : ComputableInPolyTime (fun p : NativeQuestionLayout => p.1.1)
      nativeQuestionLayoutEncoding encUnary := by
    unfold nativeQuestionLayoutEncoding nativeSeededLayoutEncoding
    fun_prop
  have hs : ComputableInPolyTime (fun p : NativeQuestionLayout => p.1.2.1.2)
      nativeQuestionLayoutEncoding encUnary := by
    unfold nativeQuestionLayoutEncoding nativeSeededLayoutEncoding nativeEnumerationEncoding
    fun_prop
  have hh : ComputableInPolyTime
      (fun p : NativeQuestionLayout => p.1.2.1.1 + p.1.2.1.2)
      nativeQuestionLayoutEncoding encUnary := by
    unfold nativeQuestionLayoutEncoding nativeSeededLayoutEncoding nativeEnumerationEncoding
    fun_prop
  have hw := ComputableInPolyTime.unary_mul.comp
    (hh.prod (nativeFieldExponent_polytime.comp (hh.prod hs)))
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3)
    (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.unary_add' hw hw))

/-- Only the first component is sent. The tape is private state retained
for the deterministic acceptance phase. -/
noncomputable def nativeRandomQuestionState (left right : List Bool → List Bool)
    (p : NativeQuestionLayout) : ProbComp (Option NativeQuestionPair × List Bool) :=
  (fun w => (nativeSeededQuestions left right (p,w),w)) <$>
    BitString.sampleList (nativeQuestionCoinCount p)

/-- The verifier's reusable hidden tape is drawn by a strict fair-coin machine. -/
theorem nativePrivateQuestionTape_ppt :
    IsPPTOn nativeQuestionLayoutEncoding encBits
      (fun p => BitString.sampleList (nativeQuestionCoinCount p)) :=
  nativeQuestionCoinCount_polytime.sampleList

/-- This is the emitted question law, with the private state removed. -/
noncomputable def nativeRandomQuestions (left right : List Bool → List Bool)
    (p : NativeQuestionLayout) : ProbComp (Option NativeQuestionPair) :=
  (fun w => nativeSeededQuestions left right (p,w)) <$> BitString.sampleList
    (nativeQuestionCoinCount p)

theorem nativeRandomQuestions_ppt {left right : List Bool → List Bool}
    (hl : ComputableInPolyTime left encBits encBits)
    (hr : ComputableInPolyTime right encBits encBits) :
    IsPPTOn nativeQuestionLayoutEncoding (encOption nativeQuestionPairEncoding)
      (nativeRandomQuestions left right) :=
  IsPPTOn.of_seeded nativeQuestionCoinCount_polytime (nativeSeededQuestions_polytime hl hr)

theorem nativeRandomQuestions_public_projection (left right : List Bool → List Bool)
    (p : NativeQuestionLayout) :
    ProbComp.eval (nativeRandomQuestions left right p) =
      (ProbComp.eval (nativeRandomQuestionState left right p)).map Prod.fst := by
  simp only [nativeRandomQuestions, nativeRandomQuestionState, ProbComp.eval_map, PMF.map_comp]
  rfl

theorem nativeUniformList_eq_seed (k h e : ℕ) :
    BitString.uniformList (3 + (k + (h*e + h*e))) =
      (PMF.uniformOfFintype (BinaryWord (FiveSeedIndex (Fin k) (Fin e) h))).map
        (fun w => ((nativeUniformSeedEquiv k h e) w).val) := by
  let f := (nativeDrawIndexEquiv k h e).arrowCongr boolBinary.symm
  unfold BitString.uniformList
  rw [← PMF.uniformOfFintype_map_equiv f,PMF.map_comp]
  rfl

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)

theorem nativeQuestionCoinCount_actual :
    nativeQuestionCoinCount (nativeActualQuestionLayout m s k) = 3 + (k + (h*E + h*E)) := rfl

/-- A simple explicit polynomial envelope for the native fair-coin budget. -/
theorem nativeQuestionCoinCount_bound :
    nativeQuestionCoinCount (nativeActualQuestionLayout m s k) ≤
      3 + (k + (2 * (h * (25600 * (h + 1))))) := by
  have hs : s ≤ h := by unfold wireCount; omega
  have hl : E < 2 ^ E := Nat.lt_two_pow_self
  have he := (hl.trans (fieldPower_linear hs)).le
  have hx := Nat.mul_le_mul_left h he
  rw [nativeQuestionCoinCount_actual]
  omega

end Papers.LowTotalDegree.Tuple
