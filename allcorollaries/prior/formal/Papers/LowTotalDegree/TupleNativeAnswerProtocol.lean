module

public import Papers.LowTotalDegree.TupleNativeSeededQuestions
import Mathlib.Tactic

/-! The native two-phase protocol sends precisely the original indicated
packets, retains the same private tape, and then decides on the replies. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram Finset DiagonalSampling EndToEnd

abbrev NativeProtocolInput := NativeQuestionLayout × (List Bool × NativeQuestionPair)

def nativeProtocolInputEncoding : NativeProtocolInput ↪ List Bool :=
  encPair nativeQuestionLayoutEncoding (encPair encBits nativeQuestionPairEncoding)

abbrev NativeProtocolOutput := Option NativeQuestionPair × Bool

def nativeProtocolOutputEncoding : NativeProtocolOutput ↪ List Bool :=
  encPair (encOption nativeQuestionPairEncoding) encBool

/-- The question component does not access the replies. Only that component
is emitted; the uniform tape is retained by the verifier. -/
def nativeAnswerProtocol (left right : List Bool → List Bool)
    (gen : List Bool → List NativeRawClauseGate) (p : NativeProtocolInput) :
    NativeProtocolOutput :=
  (nativeSeededQuestions left right (p.1,p.2.1), nativeSeededVerifier gen (p.1.1,p.2))

theorem nativeAnswerProtocol_polytime {left right : List Bool → List Bool}
    {gen : List Bool → List NativeRawClauseGate}
    (hl : ComputableInPolyTime left encBits encBits)
    (hr : ComputableInPolyTime right encBits encBits)
    (hg : ComputableInPolyTime gen encBits (encList nativeRawClauseGateEncoding)) :
    ComputableInPolyTime (nativeAnswerProtocol left right gen) nativeProtocolInputEncoding
      nativeProtocolOutputEncoding := by
  have hq : ComputableInPolyTime (fun p : NativeProtocolInput => (p.1,p.2.1))
      nativeProtocolInputEncoding nativeSeededQuestionEncoding := by
    unfold nativeProtocolInputEncoding nativeSeededQuestionEncoding
    fun_prop
  have ha : ComputableInPolyTime (fun p : NativeProtocolInput => (p.1.1,p.2))
      nativeProtocolInputEncoding nativeSeededEncoding := by
    unfold nativeProtocolInputEncoding nativeQuestionLayoutEncoding nativeQuestionPairEncoding
      nativeSeededEncoding
    fun_prop
  exact (nativeSeededQuestions_polytime hl hr).comp hq
    |>.prod ((nativeSeededVerifier_polytime hg).comp ha)

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "L" => canonicalFiveLayout m s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)
local notation "Raw" => NativeUniformTape (3 + (k + (h*E + h*E)))

/-- The visible serialization of the original typed question pair. There is
no place in either packet for any seed register beyond that original view. -/
noncomputable def nativeOriginalQuestionWords (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (q : FiveDraw (BinaryWord (Fin k)) Bits h) : NativeQuestionPair :=
  letI := searchedExecutableBinaryField h s modulus hm
  letI := searchedBinaryCharacteristic h s modulus hm
  letI := ZMod.algebra Bits 2
  (nativeBoolPacket (binaryAlicePacket el er
    (fiveAliceQuestion L (fun u => (W.left u).1) (fun u => (W.right u).1)
      q.1 q.2.1 q.2.2.1 q.2.2.2)),
    nativeBoolPacket (binaryBobPacket (m := m) (s := s) q.1 q.2.1))

set_option maxHeartbeats 800000 in
-- Definitional equality compares the full dependent field-wire encoding.
theorem nativeAnswerProtocol_actual (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Q : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (w : Seed) (a b : List (ZMod 2)) :
    let _ := searchedExecutableBinaryField h s modulus hm
    let _ := searchedBinaryCharacteristic h s modulus hm
    let _ := ZMod.algebra Bits 2
    let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
    nativeAnswerProtocol Q.left Q.right P.gen
      (nativeActualQuestionLayout m s k,((nativeUniformSeedEquiv k h E) w).val,
        nativeBoolPacket a,nativeBoolPacket b) =
    (some (nativeOriginalQuestionWords W el er modulus hm q),chargedBinaryAcceptOnPackets W w a b)
      := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  apply Prod.ext
  · exact nativeSeededQuestions_actual W el er Q modulus hm w
  · change nativeSeededVerifier P.gen (nativeActualSeededLayout m s k,
      ((nativeUniformSeedEquiv k h E) w).val,nativeBoolPacket a,nativeBoolPacket b) =
      chargedBinaryAcceptOnPackets W w a b
    exact nativeSeededVerifier_actual W P modulus hm w a b

/-- Exact distribution of emitted words for a uniformly random full-length
private tape, against any real-valued statistic of the joint output. -/
theorem nativeSeededQuestions_uniform (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2)) (Q : NativeSourceQuestions W el er)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (f : Option NativeQuestionPair → ℝ) :
    avg univ (fun w : Raw =>
      f (nativeSeededQuestions Q.left Q.right (nativeActualQuestionLayout m s k,w.val))) =
    avg univ (fun q : FiveDraw (BinaryWord (Fin k)) Bits h =>
      f (some (nativeOriginalQuestionWords W el er modulus hm q))) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  rw [← scheduler_uniform_equiv (nativeUniformSeedEquiv k h E)]
  simp_rw [nativeSeededQuestions_actual W el er Q modulus hm]
  exact scheduler_uniform_equiv (fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm))
    (fun q => f (some (nativeOriginalQuestionWords W el er modulus hm q)))

/-- Even when reply packets are functions of the visible words, a single
uniform native tape realizes the original joint question/reply/check law. -/
theorem nativeAnswerProtocol_uniform (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Q : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (a b : List Bool → List (ZMod 2)) (f : NativeProtocolOutput → ℝ) :
    avg univ (fun w : Raw =>
      let r := (nativeSeededQuestions Q.left Q.right
        (nativeActualQuestionLayout m s k,w.val)).getD ([],[])
      f (nativeAnswerProtocol Q.left Q.right P.gen (nativeActualQuestionLayout m s k,w.val,
        nativeBoolPacket (a r.1),nativeBoolPacket (b r.2)))) =
    avg univ (fun w : Seed =>
      letI := searchedExecutableBinaryField h s modulus hm
      letI := searchedBinaryCharacteristic h s modulus hm
      letI := ZMod.algebra Bits 2
      let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
      let r := nativeOriginalQuestionWords W el er modulus hm q
      f (some r,chargedBinaryAcceptOnPackets W w (a r.1) (b r.2))) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  rw [← scheduler_uniform_equiv (nativeUniformSeedEquiv k h E)]
  apply congrArg (avg (univ : Finset Seed))
  funext w
  dsimp only
  rw [nativeSeededQuestions_actual W el er Q modulus hm]
  simp only [Option.getD_some]
  exact congrArg f (nativeAnswerProtocol_actual W el er Q P modulus hm w _ _)

/-- Every raw Boolean reply has an exact original binary-packet spelling. -/
theorem nativeBoolPacket_fromBool (w : List Bool) :
    nativeBoolPacket (w.map boolBinary) = w := by
  have he : nativeFieldBit ∘ (boolBinary : Bool → ZMod 2) = id := by
    funext b
    cases b <;> rfl
  simp only [nativeBoolPacket,List.map_map,he,List.map_id_fun,id_eq]

/-- No direction or tag is disclosed in Bob's visible packet. -/
theorem nativeOriginalQuestionWords_bob_blind (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (u : BinaryWord (Fin k)) (z v v' : Fin h → Bits) (t t' : Fin 8) :
    (nativeOriginalQuestionWords W el er modulus hm (u,z,v,t)).2 =
      (nativeOriginalQuestionWords W el er modulus hm (u,z,v',t')).2 := rfl

/-- The original Alice line view is invariant along the private affine coordinate. -/
theorem nativeProtocolLineShift {F : Type} [Field F] [DecidableEq F]
    (layout : FiveLayout (Fin h)) {U₀ X₀ Y₀ : Type}
    (left : U₀ → X₀) (right : U₀ → Y₀) (u : U₀)
    (z v : Fin h → F) (c : F) :
    fiveAliceQuestion layout left right u (z + c • v) v 0 =
      fiveAliceQuestion layout left right u z v 0 := by
  by_cases hv : v = 0
  · rw [hv, smul_zero, add_zero]
  · rw [fiveAliceQuestion_line _ _ _ _ _ _ hv, fiveAliceQuestion_line _ _ _ _ _ _ hv,
      representative_eq_along (firstPivot_nonzero v hv)]

end Papers.LowTotalDegree.Tuple
