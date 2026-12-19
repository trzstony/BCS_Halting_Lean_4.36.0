module

public import Papers.LowTotalDegree.TupleNativeVerifierCore
import Mathlib.Tactic

/-! Complete native decision with actual field setup and flat replies,
when the existing source circuit and draw registers are supplied. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram

abbrev NativeSuppliedVerifierInput := NativeReplyInput × NativeDrawRegisters

def nativeSuppliedVerifierEncoding : NativeSuppliedVerifierInput ↪ List Bool :=
  encPair nativeReplyInputEncoding nativeDrawRegistersEncoding

def nativeSuppliedVerifier (p : NativeSuppliedVerifierInput) : Bool :=
  let setup := nativeLayoutFieldSetup p.1.1
  setup.2.elim false (fun modulus =>
    (nativeDecodeReplies ((p.1.1.1,setup.1),p.1.2)).elim false (fun replies =>
      nativeGivenCore (((p.1.1.1,setup.1),modulus,replies),p.2)))

private def suppliedDecoded (p : NativeSuppliedVerifierInput) : Option NativeDecodedReplies :=
  nativeDecodeReplies ((p.1.1.1,fieldExponent p.1.1.1 p.1.1.2),p.1.2)

private theorem suppliedDecoded_polytime :
    ComputableInPolyTime suppliedDecoded nativeSuppliedVerifierEncoding
      (encOption nativeDecodedRepliesEncoding) := by
  let h := ComputableInPolyTime.fst nativeReplyInputEncoding nativeDrawRegistersEncoding
  let hs := ComputableInPolyTime.fst nativeEnumerationEncoding (encPair encBits encBits)
  let hh := ComputableInPolyTime.fst encUnary encUnary
  let hr := ComputableInPolyTime.snd nativeEnumerationEncoding (encPair encBits encBits)
  have hl := hs.comp h
  have he := nativeFieldExponent_polytime.comp hl
  have hhe := (hh.comp hl).prod he
  exact nativeDecodeReplies_polytime.comp (hhe.prod (hr.comp h))

private def suppliedCoreInputs
    (p : (NativeSuppliedVerifierInput × List Bool) × NativeDecodedReplies) :
    NativeGivenCoreInput :=
  let h := p.1.1.1.1.1
  let s := p.1.1.1.1.2
  (((h,fieldExponent h s),p.1.2,p.2),p.1.1.2)

private def suppliedDecodedEncoding :
    ((NativeSuppliedVerifierInput × List Bool) × NativeDecodedReplies) ↪ List Bool :=
  encPair (encPair nativeSuppliedVerifierEncoding encBits) nativeDecodedRepliesEncoding

private theorem suppliedCoreInputs_polytime :
    ComputableInPolyTime suppliedCoreInputs suppliedDecodedEncoding nativeGivenCoreEncoding := by
  let encP := nativeSuppliedVerifierEncoding
  let encM := encPair encP encBits
  let encR := nativeDecodedRepliesEncoding
  have houter := ComputableInPolyTime.fst encM encR
  have hp := (ComputableInPolyTime.fst encP encBits).comp houter
  have hm := (ComputableInPolyTime.snd encP encBits).comp houter
  have hr := ComputableInPolyTime.snd encM encR
  have hdraw := (ComputableInPolyTime.snd nativeReplyInputEncoding
    nativeDrawRegistersEncoding).comp hp
  have hin := (ComputableInPolyTime.fst nativeReplyInputEncoding
    nativeDrawRegistersEncoding).comp hp
  have hl := (ComputableInPolyTime.fst nativeEnumerationEncoding
    (encPair encBits encBits)).comp hin
  have hh := (ComputableInPolyTime.fst encUnary encUnary).comp hl
  have he := nativeFieldExponent_polytime.comp hl
  exact ((hh.prod he).prod (hm.prod hr)).prod hdraw

private def suppliedApply (p : NativeSuppliedVerifierInput) (m : List Bool) : Bool :=
  (suppliedDecoded p).elim false (fun r => nativeGivenCore (suppliedCoreInputs ((p,m),r)))

private theorem suppliedApply_polytime :
    ComputableInPolyTime (fun p : NativeSuppliedVerifierInput × List Bool => suppliedApply p.1 p.2)
      (encPair nativeSuppliedVerifierEncoding encBits) encBool := by
  have hdec := suppliedDecoded_polytime.comp
    (ComputableInPolyTime.fst nativeSuppliedVerifierEncoding encBits)
  have hcore : ComputableInPolyTime
      (fun p : (NativeSuppliedVerifierInput × List Bool) × NativeDecodedReplies =>
        nativeGivenCore (suppliedCoreInputs p)) suppliedDecodedEncoding encBool :=
    nativeGivenCore_polytime.comp suppliedCoreInputs_polytime
  have h := hdec.optionElimWithInput
    (body := fun p r => nativeGivenCore (suppliedCoreInputs (p,r)))
    (ComputableInPolyTime.const false) hcore
  exact h

theorem nativeSuppliedVerifier_polytime :
    ComputableInPolyTime nativeSuppliedVerifier nativeSuppliedVerifierEncoding encBool := by
  have hin := ComputableInPolyTime.fst nativeReplyInputEncoding nativeDrawRegistersEncoding
  have hhs := (ComputableInPolyTime.fst nativeEnumerationEncoding
    (encPair encBits encBits)).comp hin
  have hsetup := nativeLayoutFieldSetup_polytime.comp hhs
  have h := hsetup.snd'.optionElimWithInput
    (body := suppliedApply) (ComputableInPolyTime.const false) suppliedApply_polytime
  exact h.of_enc_eq (fun _ => rfl)

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin h → Bits
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)

theorem nativeSuppliedVerifier_counted (G : CircuitCheck (Fin h) s)
    (z v : Pt) (t : Fin 8) (alice bob : List (ZMod 2)) :
    nativeSuppliedVerifier (((h,s),nativeBoolPacket alice,nativeBoolPacket bob),
      nativeTypedDrawRegisters G z v t) =
      match (parseBinaryAliceReply (m := m) (s := s) alice,
          parseBinaryBobReply (m := m) (s := s) bob) with
      | (some a,some b) => (chargedSearchedAnswerVerifier (fun _ : Unit => G) () z v t a b).1
      | _ => false := by
  have hs : s ≤ h := by unfold wireCount; omega
  obtain ⟨modulus, hp, hsearch⟩ := nativeLayoutFieldSetup_succeeds hs
  have hmod : searchBinaryModulus E = some modulus := by
    rwa [← chargedSearchModulus_exact]
  simp only [nativeSuppliedVerifier, hp, Option.elim_some, nativeDecodeReplies,
    nativeParseAliceReply_compatible, nativeParseBobReply_compatible]
  cases parseBinaryAliceReply (m := m) (s := s) alice <;>
    cases parseBinaryBobReply (m := m) (s := s) bob <;>
    simp only [Option.map_none, Option.map_some, Option.elim_none, Option.elim_some,
      bind, Option.bind_none, Option.bind_some, pure]
  rw [nativeGivenCore_counted modulus hmod, searchedVerifierCoreCharged_exact,
    chargedSearchedAnswerVerifier_exact]

/-- Connect the checked native supplied registers to the exact sampled packet
acceptance law. The source callbacks and seed-to-register data are inputs here. -/
theorem nativeSuppliedVerifier_actual (W : BinaryDrawSource m s k X Y)
    (w : Seed) (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus) (alice bob : List (ZMod 2)) :
    let _ := searchedExecutableBinaryField h s modulus hm
    let _ := searchedBinaryCharacteristic h s modulus hm
    let _ := ZMod.algebra Bits 2
    let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
    nativeSuppliedVerifier (((h,s),nativeBoolPacket alice,nativeBoolPacket bob),
      nativeTypedDrawRegisters (W.circuit q.1).1 q.2.1 q.2.2.1 q.2.2.2) =
      chargedBinaryAcceptOnPackets W w alice bob := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
  change nativeSuppliedVerifier (((h,s),nativeBoolPacket alice,nativeBoolPacket bob),
    nativeTypedDrawRegisters (W.circuit q.1).1 q.2.1 q.2.2.1 q.2.2.2) = _
  rw [nativeSuppliedVerifier_counted]
  unfold chargedBinaryAcceptOnPackets
  cases parseBinaryAliceReply (m := m) (s := s) alice <;>
    cases parseBinaryBobReply (m := m) (s := s) bob
  all_goals try rfl
  case some.some a b =>
    change (chargedSearchedAnswerVerifier (fun _ : Unit => (W.circuit q.1).1)
      () q.2.1 q.2.2.1 q.2.2.2 a b).1 =
      ((chargedBinaryDraw W w a b).1.map (fun r => r.2.2)).getD false
    rw [chargedBinaryDraw_eq_with W modulus hm, chargedSearchedAnswerVerifier_exact]
    simp only [Option.map_some, Option.getD_some, chargedBinaryDrawWith]
    exact (searchedVerifierCoreCharged_exact _ modulus hm () q.2.1 q.2.2.1 q.2.2.2 a b).symm

end Papers.LowTotalDegree.Tuple
