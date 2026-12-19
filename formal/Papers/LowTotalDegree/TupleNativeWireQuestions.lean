module

public import Papers.LowTotalDegree.TupleNativeWireRows
import Mathlib.Tactic

/-! Exact native parsing of Bob's seed/point packet and of the raw source
prefix plus public-width field address in Alice's prediction packet. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

abbrev NativeQuestionInput := (ℕ × (ℕ × ℕ)) × List Bool

def nativeQuestionEncoding : NativeQuestionInput ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary)) encBits

def nativeQuestionBodyEncoding : (List Bool × List (List Bool)) ↪ List Bool :=
  encPair encBits (encList encBits)

/-- Use a fixed-length prefix and check both prefix and suffix exactly. -/
def nativeParseBobQuestion (p : NativeQuestionInput) : Option (List Bool × List (List Bool)) :=
  let headBits := p.2.take p.1.1
  if headBits.length = p.1.1 then
    (nativeParseRows (p.1.2,p.2.drop p.1.1)).map (fun rows => (headBits,rows))
  else none

theorem nativeParseBobQuestion_polytime :
    ComputableInPolyTime nativeParseBobQuestion nativeQuestionEncoding
      (encOption nativeQuestionBodyEncoding) := by
  have hf : ComputableInPolyTime (fun p : NativeQuestionInput => (p.1.2,p.2.drop p.1.1))
      nativeQuestionEncoding nativeRowsEncoding := by
    unfold nativeQuestionEncoding nativeRowsEncoding
    fun_prop
  have hp : ComputableInPolyTime (fun p : NativeQuestionInput => p.2.take p.1.1)
      nativeQuestionEncoding encBits := by unfold nativeQuestionEncoding; fun_prop
  have hlen : ComputableInPolyTime (fun p : NativeQuestionInput => (p.2.take p.1.1).length == p.1.1)
      nativeQuestionEncoding encBool := by unfold nativeQuestionEncoding; fun_prop
  have hbody : ComputableInPolyTime (fun p : NativeQuestionInput × List (List Bool) =>
      (p.1.2.take p.1.1.1,p.2)) (encPair nativeQuestionEncoding (encList encBits))
      nativeQuestionBodyEncoding := (hp.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)
  have h := hlen.ite ((nativeParseRows_polytime.comp hf).optionMapWithInput
    (f := fun p rows => (p.2.take p.1.1,rows)) hbody) (ComputableInPolyTime.const none)
  refine h.of_enc_eq (fun p => ?_)
  simp only [nativeParseBobQuestion, Function.comp_apply, beq_eq_decide, decide_eq_true_eq]

@[simp] theorem nativeBoolPacket_take (word : List (ZMod 2)) (k : ℕ) :
    (nativeBoolPacket word).take k = nativeBoolPacket (word.take k) := by
  simp [nativeBoolPacket, List.map_take]

@[simp] theorem nativeBoolPacket_drop (word : List (ZMod 2)) (k : ℕ) :
    (nativeBoolPacket word).drop k = nativeBoolPacket (word.drop k) := by
  simp [nativeBoolPacket, List.map_drop]

variable {m : Fin 5 → ℕ} {s k : ℕ}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s

/-- The exact successful value and malformed rejection agree on every
flat Bob question, including a truncated source seed. -/
theorem nativeParseBobQuestion_compatible (word : List (ZMod 2)) :
    nativeParseBobQuestion ((k,h,E),nativeBoolPacket word) =
      (parseBinaryBobPacket (m := m) (s := s) (k := k) word).map (fun q =>
        (nativeBoolPacket (List.ofFn q.1),List.ofFn (fun i => residueBoolWord (q.2 i)))) := by
  unfold nativeParseBobQuestion parseBinaryBobPacket
  simp only [nativeBoolPacket_take, nativeBoolPacket_drop, nativeBoolPacket_length]
  by_cases hl : (word.take k).length = k
  · let u : Fin k → ZMod 2 := fun i => (word.take k)[i.val]'(by rw [hl]; exact i.isLt)
    have hu : parseBinaryFixed k (word.take k) = some u := by simp [u, parseBinaryFixed, hl]
    rw [hu, ite_eq_left hl, nativeParseRows_compatible]
    have hword := (parseBinaryFixed_eq_some_iff _ _).mp hu
    simp only [bind, Option.bind_some, pure, Option.map_map]
    cases parseBinaryCoefficientPacket h E (word.drop k) <;> simp [hword]
  · have hn : ¬ k ≤ word.length := fun he => hl (by simp [List.length_take, Nat.min_eq_left he])
    simp [hn, parseBinaryFixed]

/-- Alice's two original source questions have a potentially variable-length
prefix. This parser preserves the entire prefix literally and checks exactly
the public-width suffix. Its own source codec can then inspect that prefix. -/
def nativeSplitPrediction (p : NativeRowsInput) : Option (List Bool × List (List Bool)) :=
  let n := p.2.length - p.1.1 * p.1.2
  (nativeParseRows (p.1,p.2.drop n)).map (fun rows => (p.2.take n,rows))

theorem nativeSplitPrediction_polytime :
    ComputableInPolyTime nativeSplitPrediction nativeRowsEncoding
      (encOption nativeQuestionBodyEncoding) := by
  have hsplit : ComputableInPolyTime
      (fun p : NativeRowsInput => (p.1,p.2.drop (p.2.length - p.1.1 * p.1.2)))
      nativeRowsEncoding nativeRowsEncoding := by
    unfold nativeRowsEncoding
    fun_prop
  apply (nativeParseRows_polytime.comp hsplit).optionMapWithInput
    (f := fun p rows => (p.2.take (p.2.length - p.1.1 * p.1.2),rows))
  unfold nativeRowsEncoding nativeQuestionBodyEncoding
  fun_prop

theorem nativeSplitPrediction_encode {n e : ℕ} (headBits : List (ZMod 2))
    (z : Fin n → Vector (ZMod 2) e) :
    nativeSplitPrediction ((n,e),nativeBoolPacket (headBits ++ binaryCoefficientPacket z)) =
      some (nativeBoolPacket headBits,List.ofFn (fun i => residueBoolWord (z i))) := by
  simp [nativeSplitPrediction, nativeParseRows_encode]

end Papers.LowTotalDegree.Tuple
