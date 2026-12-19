module

public import Papers.LowTotalDegree.TupleNativeWireReplies
public import Papers.LowTotalDegree.TupleNativeSourceTape
import Mathlib.Tactic

/-! Attach the native field setup and actual flat reply parsers to an
acceptance core. The core interface exposes the checked modulus and the
literal verifier rows; malformed submissions never reach it. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram

abbrev NativeReplyInput := (ℕ × ℕ) × (List Bool × List Bool)

def nativeReplyInputEncoding : NativeReplyInput ↪ List Bool :=
  encPair nativeEnumerationEncoding (encPair encBits encBits)

abbrev NativeDecodedReplies := NativeAliceRows × List (List Bool)

def nativeDecodedRepliesEncoding : NativeDecodedReplies ↪ List Bool :=
  encPair nativeAliceRowsEncoding (encList encBits)

/-- Parse both replies at the supplied layout width; none on either side is rejection. -/
def nativeDecodeReplies (p : NativeReplyInput) : Option NativeDecodedReplies := do
  let a ← nativeParseAliceReply (p.1,p.2.1)
  let b ← nativeParseBobReply (p.1,p.2.2)
  pure (a,b)

theorem nativeDecodeReplies_polytime :
    ComputableInPolyTime nativeDecodeReplies nativeReplyInputEncoding
      (encOption nativeDecodedRepliesEncoding) := by
  have ha : ComputableInPolyTime (fun p : NativeReplyInput => (p.1,p.2.1))
      nativeReplyInputEncoding nativeRowsEncoding := by
    unfold nativeReplyInputEncoding nativeEnumerationEncoding nativeRowsEncoding
    fun_prop
  have hb : ComputableInPolyTime (fun p : NativeReplyInput => (p.1,p.2.2))
      nativeReplyInputEncoding nativeRowsEncoding := by
    unfold nativeReplyInputEncoding nativeEnumerationEncoding nativeRowsEncoding
    fun_prop
  have hbody : ComputableInPolyTime (fun p : NativeReplyInput × NativeAliceRows =>
      ((nativeParseBobReply (p.1.1,p.1.2.2)).map (fun b => (p.2,b))))
      (encPair nativeReplyInputEncoding nativeAliceRowsEncoding)
      (encOption nativeDecodedRepliesEncoding) := by
    have hin := (nativeParseBobReply_polytime.comp hb).comp
      (ComputableInPolyTime.fst nativeReplyInputEncoding nativeAliceRowsEncoding)
    apply hin.optionMapWithInput (f := fun p b => (p.2,b))
    unfold nativeDecodedRepliesEncoding
    fun_prop
  have h := (nativeParseAliceReply_polytime.comp ha).optionElimWithInput
    (body := fun p a => (nativeParseBobReply (p.1,p.2.2)).map (fun b => (a,b)))
    (ComputableInPolyTime.const none) hbody
  refine h.of_enc_eq (fun p => ?_)
  simp only [nativeDecodeReplies, Function.comp_apply]
  cases nativeParseAliceReply (p.1,p.2.1) <;>
    cases nativeParseBobReply (p.1,p.2.2) <;> rfl

abbrev NativePacketCore := (ℕ × ℕ) × (List Bool × NativeDecodedReplies)

def nativePacketCoreEncoding : NativePacketCore ↪ List Bool :=
  encPair nativeEnumerationEncoding (encPair encBits nativeDecodedRepliesEncoding)

/-- Public input is (h,s), not (h,e): the native machine computes the actual
exponent and finds the actual modulus before handing off to the core. -/
def nativePacketDecision (core : NativePacketCore → Bool) (p : NativeReplyInput) : Bool :=
  let setup := nativeLayoutFieldSetup p.1
  match setup.2 with
  | none => false
  | some modulus =>
    match nativeDecodeReplies ((p.1.1,setup.1),p.2) with
    | none => false
    | some replies => core ((p.1.1,setup.1),modulus,replies)

theorem nativePacketDecision_polytime {core : NativePacketCore → Bool}
    (hcore : ComputableInPolyTime core nativePacketCoreEncoding encBool) :
    ComputableInPolyTime (nativePacketDecision core) nativeReplyInputEncoding encBool := by
  let encM := encPair nativeReplyInputEncoding encBits
  have hl : ComputableInPolyTime (fun p : NativeReplyInput => p.1)
      nativeReplyInputEncoding nativeEnumerationEncoding :=
    ComputableInPolyTime.fst nativeEnumerationEncoding (encPair encBits encBits)
  have hs := nativeLayoutFieldSetup_polytime.comp hl
  have hhe : ComputableInPolyTime (fun p : NativeReplyInput =>
      (p.1.1,(nativeLayoutFieldSetup p.1).1)) nativeReplyInputEncoding nativeEnumerationEncoding :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp hl).prod
      (nativeFieldExponent_polytime.comp hl)
  have hdecode : ComputableInPolyTime
      (fun p : NativeReplyInput => nativeDecodeReplies ((p.1.1,(nativeLayoutFieldSetup p.1).1),p.2))
      nativeReplyInputEncoding (encOption nativeDecodedRepliesEncoding) :=
    nativeDecodeReplies_polytime.comp
      (hhe.prod (ComputableInPolyTime.snd nativeEnumerationEncoding (encPair encBits encBits)))
  have hbody : ComputableInPolyTime
      (fun p : (NativeReplyInput × List Bool) × NativeDecodedReplies =>
        core ((p.1.1.1.1,(nativeLayoutFieldSetup p.1.1.1).1),p.1.2,p.2))
      (encPair encM nativeDecodedRepliesEncoding) encBool := by
    apply hcore.comp
    have hp := (ComputableInPolyTime.fst nativeReplyInputEncoding encBits).comp
      (ComputableInPolyTime.fst encM nativeDecodedRepliesEncoding)
    exact (hhe.comp hp).prod
      (((ComputableInPolyTime.snd nativeReplyInputEncoding encBits).comp
        (ComputableInPolyTime.fst encM nativeDecodedRepliesEncoding)).prod
        (ComputableInPolyTime.snd encM nativeDecodedRepliesEncoding))
  have hrun : ComputableInPolyTime
      (fun p : NativeReplyInput × List Bool =>
        match nativeDecodeReplies ((p.1.1.1,(nativeLayoutFieldSetup p.1.1).1),p.1.2) with
        | none => false
        | some r => core ((p.1.1.1,(nativeLayoutFieldSetup p.1.1).1),p.2,r))
      encM encBool := by
    have hn := hdecode.comp (ComputableInPolyTime.fst nativeReplyInputEncoding encBits)
    have hh := hn.optionElimWithInput
      (body := fun p r => core ((p.1.1.1,(nativeLayoutFieldSetup p.1.1).1),p.2,r))
      (ComputableInPolyTime.const false) hbody
    refine hh.of_enc_eq (fun p => ?_)
    simp only [Function.comp_apply]
    cases nativeDecodeReplies ((p.1.1.1,(nativeLayoutFieldSetup p.1.1).1),p.1.2) <;> rfl
  have hf := hs.snd'.optionElimWithInput
    (body := fun p modulus =>
      match nativeDecodeReplies ((p.1.1,(nativeLayoutFieldSetup p.1).1),p.2) with
      | none => false
      | some r => core ((p.1.1,(nativeLayoutFieldSetup p.1).1),modulus,r))
    (ComputableInPolyTime.const false) hrun
  refine hf.of_enc_eq (fun p => ?_)
  simp only [nativePacketDecision, Function.comp_apply]
  cases (nativeLayoutFieldSetup p.1).2 <;> rfl

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Reply" => FiveAnswer Bits h (4 * h)
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)

theorem nativePacketDecision_compatible (W : BinaryDrawSource m s k X Y)
    (w : Seed) (core : NativePacketCore → Bool)
    (hcore : ∀ (modulus : Vector (ZMod 2) (E + 1)),
      searchBinaryModulus E = some modulus → ∀ (a : Reply) (b : AnswerIndex h → Bits),
        core ((h, E), residueBoolWord modulus, nativeTypedAliceRows a, nativeTypedBobRows b) =
          ((chargedBinaryDraw W w a b).1.map (fun r => r.2.2)).getD false)
    (alice bob : List (ZMod 2)) :
    nativePacketDecision core ((h,s),nativeBoolPacket alice,nativeBoolPacket bob) =
      chargedBinaryAcceptOnPackets W w alice bob := by
  have hs : s ≤ h := by unfold wireCount; omega
  obtain ⟨modulus, hm, hsearch⟩ := nativeLayoutFieldSetup_succeeds hs
  have hmod : searchBinaryModulus E = some modulus := by
    rwa [← chargedSearchModulus_exact]
  simp only [nativePacketDecision, hm, nativeDecodeReplies, nativeParseAliceReply_compatible,
    nativeParseBobReply_compatible, chargedBinaryAcceptOnPackets]
  cases parseBinaryAliceReply (m := m) (s := s) alice <;>
    cases parseBinaryBobReply (m := m) (s := s) bob <;>
    simp only [Option.map_none, Option.map_some, bind, Option.bind_none, Option.bind_some, pure]
  apply hcore modulus hmod

end Papers.LowTotalDegree.Tuple
