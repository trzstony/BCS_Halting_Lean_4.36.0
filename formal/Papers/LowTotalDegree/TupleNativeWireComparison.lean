module

public import Papers.LowTotalDegree.TupleNativeWireLineCheck
import Mathlib.Tactic

/-! The native comparison dispatch preserves all eight branch tags and
every allowed or mismatched reply constructor. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- Experiment tag, Alice reply tag, and the line-check registers
(the same flat array fields also hold a prediction or dummy reply). -/
abbrev NativeComparisonInput := (ℕ × ℕ) × NativeLineCheckInput

def nativeComparisonEncoding : NativeComparisonInput ↪ List Bool :=
  encPair nativeEnumerationEncoding nativeLineCheckEncoding

def nativeComparison (p : NativeComparisonInput) : Bool :=
  if p.1.1 = 0 then
    if p.1.2 = 0 then nativeLineReplyAgree p.2 else false
  else if p.1.1 ≤ 5 then
    if p.1.2 = 1 then p.2.2.1.getD 0 [] == p.2.2.2.getD (p.1.1 - 1) [] else false
  else p.1.2 == 2

theorem nativeComparison_polytime :
    ComputableInPolyTime nativeComparison nativeComparisonEncoding encBool := by
  have ht : ComputableInPolyTime (fun p : NativeComparisonInput => p.1.1)
      nativeComparisonEncoding encUnary := by unfold nativeComparisonEncoding; fun_prop
  have ha : ComputableInPolyTime (fun p : NativeComparisonInput => p.1.2)
      nativeComparisonEncoding encUnary := by unfold nativeComparisonEncoding; fun_prop
  have hp : ComputableInPolyTime (fun p : NativeComparisonInput => p.2)
      nativeComparisonEncoding nativeLineCheckEncoding := by
    unfold nativeComparisonEncoding
    fun_prop
  have hl : ComputableInPolyTime (fun p : NativeComparisonInput => p.2.2.1)
      nativeComparisonEncoding (encList encBits) := by
    unfold nativeComparisonEncoding nativeLineCheckEncoding
    fun_prop
  have hr : ComputableInPolyTime (fun p : NativeComparisonInput => p.2.2.2)
      nativeComparisonEncoding (encList encBits) := by
    unfold nativeComparisonEncoding nativeLineCheckEncoding
    fun_prop
  have hidx := ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 1)
  have hval := (ComputableInPolyTime.listGetDWithInput hl (ComputableInPolyTime.const 0) []).beq
    (ComputableInPolyTime.listGetDWithInput hr hidx [])
  have hle := ComputableInPolyTime.unary_le' ht (ComputableInPolyTime.const 5)
  have hf := (ht.beq (ComputableInPolyTime.const 0)).ite
    ((ha.beq (ComputableInPolyTime.const 0)).ite (nativeLineReplyAgree_polytime.comp hp)
      (ComputableInPolyTime.const false))
    (hle.ite ((ha.beq (ComputableInPolyTime.const 1)).ite hval (ComputableInPolyTime.const false))
      (ha.beq (ComputableInPolyTime.const 2)))
  refine hf.of_enc_eq (fun p => ?_)
  simp only [nativeComparison, Function.comp_apply, beq_eq_decide, decide_eq_true_eq]

variable {m : Fin 5 → ℕ} {s : ℕ}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s

theorem nativeComparison_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (z v : Fin h → Bits) (t : Fin 8) (a : FiveAnswer Bits h (4 * h))
    (b : AnswerIndex h → Bits) :
    nativeComparison ((t.val,(nativeTypedAliceRows (m := m) (s := s) a).1),
      (((h,E),residueBoolWord modulus,List.ofFn (fun i => residueBoolWord (z i)),
        List.ofFn (fun i => residueBoolWord (v i))),
        (nativeTypedAliceRows (m := m) (s := s) a).2,nativeTypedBobRows (m := m) (s := s) b)) =
      (@chargedComparison _ (searchedExecutableBinaryField h s modulus hm) _ h (4 * h)
        (chargedFieldExpr modulus) E z v t a b).1 := by
  have ht : t.val = 0 ↔ t = 0 := ⟨fun hh => Fin.ext hh, fun hh => congrArg Fin.val hh⟩
  unfold nativeComparison chargedComparison
  simp only [ht]
  by_cases hz : t = 0
  · cases a with
    | line c =>
      simp only [hz, ite_true, dite_true, nativeTypedAliceRows]
      have hline := nativeLineReplyAgree_counted (m := m) (s := s) modulus hm z v c b
      simp only [nativeTypedAliceRows] at hline
      rw [hline]
      split
      · rename_i hp
        split
        · rfl
        · rename_i hn
          exact False.elim (hn hp)
      · rename_i hn
        split
        · rename_i hp
          exact False.elim (hn hp)
        · rfl
    | predict b => simp [hz, nativeTypedAliceRows]
    | dummy => simp [hz, nativeTypedAliceRows]
  · by_cases hh : t.val ≤ 5
    · cases a with
      | line c => simp [hz, hh, nativeTypedAliceRows]
      | dummy => simp [hz, hh, nativeTypedAliceRows]
      | predict x =>
        let i : Fin 5 := ⟨t.val - 1, by have hn : t.val ≠ 0 := mt ht.mp hz; omega⟩
        simp only [hz, ite_false, hh, ite_true, dite_true, nativeTypedAliceRows,
          List.getD_cons_zero]
        have hi : (finSumFinEquiv (Sum.inl i : AnswerIndex h)).val = t.val - 1 := rfl
        have hb := nativeLineBob_getD (m := m) (s := s) b (Sum.inl i)
        rw [hi] at hb
        rw [hb]
        change (residueBoolWord x == residueBoolWord (b (Sum.inl i))) = decide (x = b (Sum.inl i))
        simp [beq_eq_decide, (residueBoolWord_injective E).eq_iff]
    · cases a <;> simp [hz, hh, nativeTypedAliceRows]

end Papers.LowTotalDegree.Tuple
