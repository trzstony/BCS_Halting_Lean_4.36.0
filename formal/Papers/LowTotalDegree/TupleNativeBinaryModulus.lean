module

public import Papers.LowTotalDegree.TupleNativeBinaryInverse
public import Papers.LowTotalDegree.TupleChargedFieldSetup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Tactic

/-! The serialized native modulus search uses the exact candidate list,
trial-divisor degree order, descending remainder, and first-hit stopping
conditions of the existing counted field setup. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- Candidate and the tail of the monic trial divisor, both in little-endian order. -/
def nativeMonicTrial (p : List Bool × List Bool) : Bool :=
  let v := p.1
  let b := p.2
  let r := nativeBinaryReduction ((b.length,v.length - b.length),(b ++ [true],v))
  !(r == List.replicate v.length false)

theorem nativeMonicTrial_polytime :
    ComputableInPolyTime nativeMonicTrial (encPair encBits encBits) encBool := by
  have hi : ComputableInPolyTime (fun p : List Bool × List Bool =>
      ((p.2.length,p.1.length - p.2.length),(p.2 ++ [true],p.1)))
      (encPair encBits encBits) nativeReductionEncoding := by
    unfold nativeReductionEncoding
    fun_prop
  have hz : ComputableInPolyTime (fun p : List Bool × List Bool => List.replicate p.1.length false)
      (encPair encBits encBits) encBits := (ComputableInPolyTime.bitsReplicate false).comp (by
    fun_prop)
  exact ComputableInPolyTime.bool_not.comp ((nativeBinaryReduction_polytime.comp hi).beq hz)

theorem nativeMonicTrial_counted {e k : ℕ} (b : Vector (ZMod 2) e) (he : e ≤ k + 1)
    (v : Vector (ZMod 2) (k + 1)) :
    nativeMonicTrial (residueBoolWord v,residueBoolWord b) = (chargedMonicTrial b he v).1 := by
  have hb : (residueBoolWord b).length = e := by simp [residueBoolWord]
  have hv : (residueBoolWord v).length = k + 1 := by simp [residueBoolWord]
  have hm : residueBoolWord (b.push 1) = residueBoolWord b ++ [true] := by
    rw [residueBoolWord_push]
    rfl
  unfold nativeMonicTrial chargedMonicTrial
  dsimp only
  rw [hb, hv, ← hm, nativeBinaryReduction_counted (b.push 1) (k + 1 - e)
    (by omega : e + (k + 1 - e) ≤ k + 1) v, nativeBinaryZero_eq_residueBoolWord, beq_eq_decide]
  simp only [(residueBoolWord_injective (k + 1)).eq_iff]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h i
    rw [h]
    change (Vector.replicate (k + 1) (0 : ZMod 2))[i.val] = 0
    exact Vector.getElem_replicate _
  · intro h
    apply Vector.ext
    intro j hj
    change (countedRemainderLoop (b.push 1).get (k + 1 - e) (by omega) v).1.get ⟨j,hj⟩ = _
    rw [h ⟨j,hj⟩]
    exact (Vector.getElem_replicate _).symm

/-- Certify a universal scan through the guarded first-failure search.
Its native loop may still scan the remaining list framing, but makes no
further predicate calls after the first failure. -/
private theorem nativeAllWith_shortCircuit {α β γ : Type} {encIn : γ ↪ List Bool}
    {encP : β ↪ List Bool} {encA : α ↪ List Bool} {test : β × α → Bool} {par : γ → β}
    {list : γ → List α}
    (htest : ComputableInPolyTime test (encPair encP encA) encBool)
    (hpar : ComputableInPolyTime par encIn encP)
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => (list x).all (fun a => test (par x,a))) encIn encBool := by
  have hfind := ComputableInPolyTime.findWith (ComputableInPolyTime.bool_not.comp htest) hpar hlist
  have hresult := ComputableInPolyTime.bool_not.comp hfind.optionIsSome
  refine hresult.of_enc_eq fun x => ?_
  change encBool ((list x).all (fun a => test (par x,a))) =
    encBool (!((list x).find? (fun a => !test (par x,a))).isSome)
  rw [List.isSome_find?, List.all_eq_not_any_not]

/-- Check all monic trial divisors of the same degree, returning immediately
on the first successful divisor. As in the original algorithm degree zero is skipped. -/
def nativeModulusDegreeCheck (p : (ℕ × List Bool) × ℕ) : Bool :=
  if p.2 = 0 then true else
    (nativeBoundedEnumeration (p.1.1,p.2)).all (fun b => nativeMonicTrial (p.1.2,b))

theorem nativeModulusDegreeCheck_polytime :
    ComputableInPolyTime nativeModulusDegreeCheck (encPair (encPair encUnary encBits) encUnary)
      encBool := by
  let enc := encPair (encPair encUnary encBits) encUnary
  have hw : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => (p.1.1,p.2))
      enc nativeEnumerationEncoding := by
    unfold enc nativeEnumerationEncoding
    fun_prop
  have hv : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.2)
      enc encBits := by unfold enc; fun_prop
  have hz : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.2 == 0)
      enc encBool := by unfold enc; fun_prop
  have hall := nativeAllWith_shortCircuit nativeMonicTrial_polytime hv
    (nativeBoundedEnumeration_polytime.comp hw)
  change ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => if p.2 = 0 then true else
    (nativeBoundedEnumeration (p.1.1,p.2)).all (fun b => nativeMonicTrial (p.1.2,b))) enc encBool
  simpa only [beq_eq_decide, decide_eq_true_eq, Function.comp_apply] using
    hz.ite (.const true) hall

/-- The input word length determines the candidate degree. This is an ordered
short-circuit test over the same degrees as the typed algorithm. -/
def nativeCheckModulus (p : ℕ × List Bool) : Bool :=
  (List.range ((p.2.length - 1) / 2 + 1)).all (fun j => nativeModulusDegreeCheck (p,j))

theorem nativeCheckModulus_polytime :
    ComputableInPolyTime nativeCheckModulus (encPair encUnary encBits) encBool := by
  let enc := encPair encUnary encBits
  have hs : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length - 1)
      enc encUnary := by unfold enc; fun_prop
  have hd := (ComputableInPolyTime.unary_div_const 2).comp hs
  have hn := ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1)
  have hlist : ComputableInPolyTime (fun p : ℕ × List Bool => List.range ((p.2.length - 1) / 2 + 1))
      enc (encList encUnary) := by fun_prop
  exact nativeAllWith_shortCircuit nativeModulusDegreeCheck_polytime
    ComputableInPolyTime.id' hlist

private theorem native_range_map_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp

theorem nativeCheckModulus_counted {h k : ℕ} (hk : 2 ^ k ≤ nativeLayoutFieldBudget h)
    (v : Vector (ZMod 2) (k + 1)) :
    nativeCheckModulus (h,residueBoolWord v) = (chargedCheckModulus k v).1 := by
  have hv : (residueBoolWord v).length = k + 1 := by simp [residueBoolWord]
  rw [chargedCheckModulus_exact]
  unfold nativeCheckModulus checkBinaryModulus
  dsimp only
  rw [hv, Nat.add_sub_cancel, native_range_map_finRange, List.all_map]
  apply List.all_congr rfl
  intro j
  have hjle : j.val ≤ k := by have := j.isLt; omega
  have hb : 2 ^ j.val ≤ nativeLayoutFieldBudget h :=
    (Nat.pow_le_pow_right (by decide) hjle).trans hk
  simp only [Function.comp_apply, nativeModulusDegreeCheck]
  by_cases hz : j.val = 0
  · simp [hz]
  · simp only [hz, ite_false, nativeBoundedEnumeration_exact hb, chargedBinaryTails_exact,
      List.all_map]
    apply List.all_congr rfl
    intro b
    exact (nativeMonicTrial_counted b (by omega) v).trans (chargedMonicTrial_exact b _ v)

/-- Attach the high monic coefficient to precisely the original tails. -/
def nativeModulusCandidates (p : ℕ × ℕ) : List (List Bool) :=
  (nativeBoundedEnumeration p).map (· ++ [true])

theorem nativeModulusCandidates_polytime :
    ComputableInPolyTime nativeModulusCandidates nativeEnumerationEncoding (encList encBits) := by
  exact ComputableInPolyTime.mapWith
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd encBool encBits)
      (ComputableInPolyTime.const [true]))
    (ComputableInPolyTime.const false) nativeBoundedEnumeration_polytime

theorem nativeModulusCandidates_counted {h k : ℕ} (hk : 2 ^ k ≤ nativeLayoutFieldBudget h) :
    nativeModulusCandidates (h,k) =
      ((chargedBinaryTails k).1.map (fun b => b.push 1)).map residueBoolWord := by
  unfold nativeModulusCandidates
  rw [nativeBoundedEnumeration_exact hk]
  simp [List.map_map, Function.comp_def, residueBoolWord_push, nativeFieldBit]

/-- The native public layout parameter bounds the complete list but never
reorders candidates. The first passing monic field modulus is returned. -/
def nativeSearchModulus (p : ℕ × ℕ) : Option (List Bool) :=
  (nativeModulusCandidates p).find? (fun v => nativeCheckModulus (p.1,v))

theorem nativeSearchModulus_polytime :
    ComputableInPolyTime nativeSearchModulus nativeEnumerationEncoding (encOption encBits) := by
  apply ComputableInPolyTime.findWithInput nativeModulusCandidates_polytime
  apply nativeCheckModulus_polytime.comp
  unfold nativeEnumerationEncoding
  fun_prop

theorem nativeSearchModulus_counted {h k : ℕ} (hk : 2 ^ k ≤ nativeLayoutFieldBudget h) :
    nativeSearchModulus (h,k) = (chargedSearchModulus k).1.map residueBoolWord := by
  unfold nativeSearchModulus chargedSearchModulus
  dsimp only
  rw [nativeModulusCandidates_counted hk, List.find?_map, countedFind_exact]
  congr 2
  funext v
  exact nativeCheckModulus_counted hk v

theorem nativeSearchModulus_actual {h s : ℕ} (hs : s ≤ h) :
    nativeSearchModulus (h,fieldExponent h s) =
      (chargedSearchModulus (fieldExponent h s)).1.map residueBoolWord :=
  nativeSearchModulus_counted (nativeLayoutFieldBudget_fieldExponent hs)

end Papers.LowTotalDegree.Tuple
