module

public import Papers.LowTotalDegree.TupleNativeWirePivot
public import Papers.LowTotalDegree.TupleNativeWireLineRow
import Mathlib.Tactic

/-! The complete comparison for legal Alice line replies, including the
original zero-direction shortcut, literal first pivot, and every answer row. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

abbrev NativeLineCheckInput := NativeLineScalarInput × (List (List Bool) × List (List Bool))

def nativeLineCheckEncoding : NativeLineCheckInput ↪ List Bool :=
  encPair nativeLineScalarEncoding (encPair (encList encBits) (encList encBits))

def nativeLineRowAgrees (p : NativeLineCheckInput) (x : List Bool) (j : ℕ) : Bool :=
  nativeLineRowHorner ((4 * p.1.1.1 + 1,j),((p.1.2.1,x),p.2.1)) == p.2.2.getD j []

def nativeLineReplyAgree (p : NativeLineCheckInput) : Bool :=
  match nativeLineScalar p.1 with
  | none => true
  | some x => (List.range (5 + p.1.1.1)).all (nativeLineRowAgrees p x)

private theorem nativeLineRowAgrees_polytime :
    ComputableInPolyTime (fun p : (NativeLineCheckInput × List Bool) × ℕ =>
      nativeLineRowAgrees p.1.1 p.1.2 p.2)
      (encPair (encPair nativeLineCheckEncoding encBits) encUnary) encBool := by
  let enc := encPair (encPair nativeLineCheckEncoding encBits) encUnary
  have hin : ComputableInPolyTime (fun p : (NativeLineCheckInput × List Bool) × ℕ =>
      ((4 * p.1.1.1.1.1 + 1,p.2),((p.1.1.1.2.1,p.1.2),p.1.1.2.1)))
      enc nativeLineRowEncoding := by
    unfold enc nativeLineCheckEncoding nativeLineScalarEncoding nativeEnumerationEncoding
      nativeLineRowEncoding nativeHornerEncoding
    fun_prop
  have hb : ComputableInPolyTime (fun p : (NativeLineCheckInput × List Bool) × ℕ => p.1.1.2.2)
      enc (encList encBits) := by unfold enc nativeLineCheckEncoding; fun_prop
  have hi := ComputableInPolyTime.snd (encPair nativeLineCheckEncoding encBits) encUnary
  exact (nativeLineRowHorner_polytime.comp hin).beq
    (ComputableInPolyTime.listGetDWithInput hb hi [])

set_option maxHeartbeats 900000 in
-- Nested native projections and bounded scans require extra elaboration budget.
theorem nativeLineReplyAgree_polytime :
    ComputableInPolyTime nativeLineReplyAgree nativeLineCheckEncoding encBool := by
  let enc := encPair nativeLineCheckEncoding encBits
  have hindices : ComputableInPolyTime (fun p : NativeLineCheckInput × List Bool =>
      List.range (5 + p.1.1.1.1)) enc (encList encUnary) := by
    unfold enc nativeLineCheckEncoding nativeLineScalarEncoding nativeEnumerationEncoding
    fun_prop
  have hf := ComputableInPolyTime.findWithInput
    (test := fun p j => !(nativeLineRowAgrees p.1 p.2 j)) hindices
    (ComputableInPolyTime.bool_not.comp nativeLineRowAgrees_polytime)
  have hall : ComputableInPolyTime (fun p : NativeLineCheckInput × List Bool =>
      (List.range (5 + p.1.1.1.1)).all (nativeLineRowAgrees p.1 p.2)) enc encBool := by
    have hbool := ComputableInPolyTime.bool_not.comp hf.optionIsSome
    refine hbool.of_enc_eq (fun p => ?_)
    simp only [Function.comp_apply,List.isSome_find?,List.all_eq_not_any_not]
  have hp : ComputableInPolyTime (fun p : NativeLineCheckInput => p.1)
      nativeLineCheckEncoding nativeLineScalarEncoding := by
    unfold nativeLineCheckEncoding
    fun_prop
  have h := (nativeLineScalar_polytime.comp hp).optionElimWithInput
    (body := fun p x => (List.range (5 + p.1.1.1)).all (nativeLineRowAgrees p x))
    (ComputableInPolyTime.const true) hall
  refine h.of_enc_eq (fun p => ?_)
  simp only [nativeLineReplyAgree, Function.comp_apply]
  cases nativeLineScalar p.1 <;> rfl

variable {m : Fin 5 → ℕ} {s : ℕ}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s

theorem nativeLineBob_getD (b : AnswerIndex h → Bits) (i : AnswerIndex h) :
    (nativeTypedBobRows (m := m) (s := s) b).getD (finSumFinEquiv i).val [] =
      residueBoolWord (b i) := by
  unfold nativeTypedBobRows
  have hi : (finSumFinEquiv i).val <
      (List.ofFn (fun j : Fin (5 + h) => residueBoolWord (b (finSumFinEquiv.symm j)))).length :=
    by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
  change residueBoolWord (b (finSumFinEquiv.symm (finSumFinEquiv i))) = _
  rw [Equiv.symm_apply_apply]

theorem nativeLineReplyAgree_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (z v : Fin h → Bits) (c : AnswerIndex h → Fin (4 * h + 1) → Bits)
    (b : AnswerIndex h → Bits) :
    nativeLineReplyAgree (((h,E),residueBoolWord modulus,List.ofFn (fun i => residueBoolWord (z i)),
      List.ofFn (fun i => residueBoolWord (v i))),
      (nativeTypedAliceRows (m := m) (s := s) (.line c)).2,nativeTypedBobRows (m := m) (s := s) b) =
      if hv : v = (fun _ => residueZero (ZMod 2) E) then true else
        (@chargedLineComparison _ (searchedExecutableBinaryField h s modulus hm) _ h (4 * h)
          (chargedFieldExpr modulus) E z v hv c b).1 := by
  have hs : s ≤ h := by unfold wireCount; omega
  unfold nativeLineReplyAgree
  dsimp only
  rw [nativeLineScalar_counted hs modulus hm]
  by_cases hv : v = (fun _ => residueZero (ZMod 2) E)
  · simp [hv]
  · simp only [dite_eq_right hv]
    let j := nativeTypedFirstPivot modulus hm v hv
    let x : Bits := (chargedResidueDiv modulus (z j) (v j)).1
    let p : NativeLineCheckInput := (((h,E),residueBoolWord modulus,
      List.ofFn (fun i => residueBoolWord (z i)),List.ofFn (fun i => residueBoolWord (v i))),
      (nativeTypedAliceRows (m := m) (s := s) (.line c)).2,nativeTypedBobRows (m := m) (s := s) b)
    let _ := searchedExecutableBinaryField h s modulus hm
    change (List.range (5 + h)).all (nativeLineRowAgrees p (residueBoolWord x)) =
      (countedAll (fun i => let r := chargedFieldExpr modulus (wireHorner x (4 * h + 1) (c i))
        (decide (r.1 = b i),r.2 + E)) (answerIndexList h)).1
    have check (i : AnswerIndex h) :
        nativeLineRowAgrees p (residueBoolWord x) (finSumFinEquiv i).val = true ↔
          (chargedFieldExpr modulus (wireHorner x (4 * h + 1) (c i))).1 = b i := by
      unfold nativeLineRowAgrees p
      dsimp only
      rw [nativeLineRowHorner_counted modulus hm, nativeLineBob_getD]
      simp [(residueBoolWord_injective E).eq_iff]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, countedAll_exact, decide_eq_true_eq]
    constructor
    · intro hl i _
      exact (check i).mp (hl _ (List.mem_range.mpr (finSumFinEquiv i).isLt))
    · intro hr n hn
      let j : Fin (5 + h) := ⟨n,List.mem_range.mp hn⟩
      have hj := hr (finSumFinEquiv.symm j) (answerIndexList_complete _)
      have he := (check (finSumFinEquiv.symm j)).mpr hj
      rwa [Equiv.apply_symm_apply] at he

end Papers.LowTotalDegree.Tuple
