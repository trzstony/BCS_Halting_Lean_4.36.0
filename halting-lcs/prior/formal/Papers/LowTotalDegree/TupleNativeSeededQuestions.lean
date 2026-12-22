module

public import Papers.LowTotalDegree.TupleNativeQuestionGenerator
public import Papers.LowTotalDegree.TupleNativeSeededVerifier
import Mathlib.Tactic

/-! Two visible question packets, from one private uniform tape. The same
public field setup and source-question interfaces are used on each tape. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram Finset

abbrev NativeQuestionPair := List Bool × List Bool

def nativeQuestionPairEncoding : NativeQuestionPair ↪ List Bool := encPair encBits encBits

abbrev NativeQuestionLayout := NativeSeededLayout × List (ℕ × ℕ)

def nativeQuestionLayoutEncoding : NativeQuestionLayout ↪ List Bool :=
  encPair nativeSeededLayoutEncoding (encList nativeEnumerationEncoding)

abbrev NativeSeededQuestionInput := NativeQuestionLayout × List Bool

def nativeSeededQuestionEncoding : NativeSeededQuestionInput ↪ List Bool :=
  encPair nativeQuestionLayoutEncoding encBits

abbrev NativeQuestionSetup := ℕ × Option (List Bool)

def nativeQuestionSetupEncoding : NativeQuestionSetup ↪ List Bool :=
  encPair encUnary (encOption encBits)

def nativeQuestionSetup (p : NativeSeededQuestionInput) : NativeQuestionSetup :=
  nativeLayoutFieldSetup (p.1.1.2.1.1 + p.1.1.2.1.2, p.1.1.2.1.2)

theorem nativeQuestionSetup_polytime :
    ComputableInPolyTime nativeQuestionSetup nativeSeededQuestionEncoding
      nativeQuestionSetupEncoding := by
  unfold nativeQuestionSetup nativeSeededQuestionEncoding nativeQuestionLayoutEncoding
    nativeSeededLayoutEncoding nativeEnumerationEncoding nativeQuestionSetupEncoding
  exact nativeLayoutFieldSetup_polytime.comp (by
    unfold nativeEnumerationEncoding
    fun_prop)

abbrev NativeQuestionPrepared := NativeSeededQuestionInput × NativeQuestionSetup

def nativeQuestionPreparedEncoding : NativeQuestionPrepared ↪ List Bool :=
  encPair nativeSeededQuestionEncoding nativeQuestionSetupEncoding

def nativeQuestionParseInput (p : NativeQuestionPrepared) : NativeDrawSeedInput :=
  ((p.1.1.1.1, p.1.1.1.2.1.1+p.1.1.1.2.1.2, p.2.1), p.1.2)

theorem nativeQuestionParseInput_polytime :
    ComputableInPolyTime nativeQuestionParseInput nativeQuestionPreparedEncoding
      nativeDrawSeedEncoding := by
  unfold nativeQuestionParseInput nativeQuestionPreparedEncoding nativeSeededQuestionEncoding
    nativeQuestionLayoutEncoding nativeSeededLayoutEncoding nativeEnumerationEncoding
    nativeQuestionSetupEncoding nativeDrawSeedEncoding
  fun_prop

def nativeQuestionPair (left right : List Bool → List Bool)
    (p : NativeQuestionGenInput) : NativeQuestionPair :=
  (nativeAliceQuestion left right p,nativeBobQuestionPayload (p.2.1,p.2.2.2.1))

theorem nativeQuestionPair_polytime {left right : List Bool → List Bool}
    (hl : ComputableInPolyTime left encBits encBits)
    (hr : ComputableInPolyTime right encBits encBits) :
    ComputableInPolyTime (nativeQuestionPair left right) nativeQuestionGenEncoding
      nativeQuestionPairEncoding := by
  have hb : ComputableInPolyTime (fun p : NativeQuestionGenInput => (p.2.1,p.2.2.2.1))
      nativeQuestionGenEncoding (encPair encBits (encList encBits)) := by
    unfold nativeQuestionGenEncoding nativeSampledDrawEncoding
    fun_prop
  exact (nativeAliceQuestion_polytime hl hr).prod (nativeBobQuestionPayload_polytime.comp hb)

def nativeQuestionPreparedOutput (left right : List Bool → List Bool)
    (p : NativeQuestionPrepared) : Option NativeQuestionPair :=
  (nativeParseDrawSeed (nativeQuestionParseInput p)).elim none (fun d =>
    p.2.2.elim none (fun m => some (nativeQuestionPair left right (((p.2.1,m),p.1.1.2),d))))

theorem nativeQuestionPreparedOutput_polytime {left right : List Bool → List Bool}
    (hl : ComputableInPolyTime left encBits encBits)
    (hr : ComputableInPolyTime right encBits encBits) :
    ComputableInPolyTime (nativeQuestionPreparedOutput left right) nativeQuestionPreparedEncoding
      (encOption nativeQuestionPairEncoding) := by
  let enc := encPair nativeQuestionPreparedEncoding nativeSampledDrawEncoding
  have hm : ComputableInPolyTime (fun p : NativeQuestionPrepared × NativeSampledDraw => p.1.2.2)
      enc (encOption encBits) := by
    unfold enc nativeQuestionPreparedEncoding nativeQuestionSetupEncoding
    fun_prop
  have hd : ComputableInPolyTime
      (fun p : (NativeQuestionPrepared × NativeSampledDraw) × List Bool =>
        (((p.1.1.2.1,p.2),p.1.1.1.1.2),p.1.2))
      (encPair enc encBits) nativeQuestionGenEncoding := by
    unfold enc nativeQuestionGenEncoding nativeQuestionPreparedEncoding nativeSeededQuestionEncoding
      nativeQuestionLayoutEncoding nativeQuestionSetupEncoding nativeFieldParamsEncoding
    fun_prop
  have hf := (nativeQuestionPair_polytime hl hr).comp hd
  have hsome : ComputableInPolyTime
      (fun p : (NativeQuestionPrepared × NativeSampledDraw) × List Bool =>
        some (nativeQuestionPair left right (((p.1.1.2.1,p.2),p.1.1.1.1.2),p.1.2)))
      (encPair enc encBits) (encOption nativeQuestionPairEncoding) :=
    (ComputableInPolyTime.optionSome nativeQuestionPairEncoding).comp hf
  have hb := hm.optionElimWithInput
    (body := fun p m => some (nativeQuestionPair left right (((p.1.2.1,m),p.1.1.1.2),p.2)))
    (ComputableInPolyTime.const none) hsome
  exact (nativeParseDrawSeed_polytime.comp nativeQuestionParseInput_polytime).optionElimWithInput
    (body := fun p d => p.2.2.elim none
      (fun m => some (nativeQuestionPair left right (((p.2.1,m),p.1.1.2),d))))
    (ComputableInPolyTime.const none) hb

def nativeSeededQuestions (left right : List Bool → List Bool)
    (p : NativeSeededQuestionInput) : Option NativeQuestionPair :=
  nativeQuestionPreparedOutput left right (p,nativeQuestionSetup p)

theorem nativeSeededQuestions_polytime {left right : List Bool → List Bool}
    (hl : ComputableInPolyTime left encBits encBits)
    (hr : ComputableInPolyTime right encBits encBits) :
    ComputableInPolyTime (nativeSeededQuestions left right) nativeSeededQuestionEncoding
      (encOption nativeQuestionPairEncoding) :=
  (nativeQuestionPreparedOutput_polytime hl hr).comp
    ((ComputableInPolyTime.id' (encIn := nativeSeededQuestionEncoding)).prod
      nativeQuestionSetup_polytime)

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "N" => clauseInputCount m
local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "L" => canonicalFiveLayout m s
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)
local notation "Raw" => NativeUniformTape (3 + (k + (h*E + h*E)))

/-- Native deterministic implementations of the two original source question
words on exactly the manuscript's fixed-width source seed domain. -/
structure NativeSourceQuestions (W : BinaryDrawSource m s k X Y)
    (encodeLeft : X → List (ZMod 2)) (encodeRight : Y → List (ZMod 2)) where
  left : List Bool → List Bool
  right : List Bool → List Bool
  left_time : ComputableInPolyTime left encBits encBits
  right_time : ComputableInPolyTime right encBits encBits
  left_exact (u : BinaryWord (Fin k)) :
    left (nativeBoolPacket (List.ofFn u)) = nativeBoolPacket (encodeLeft (W.left u).1)
  right_exact (u : BinaryWord (Fin k)) :
    right (nativeBoolPacket (List.ofFn u)) = nativeBoolPacket (encodeRight (W.right u).1)

def nativeActualSeededLayout (m : Fin 5 → ℕ) (s k : ℕ) : NativeSeededLayout :=
  (k,((clauseInputCount m,s),List.ofFn (fun i => ((canonicalFiveLayout m s).literal i).val)))

def nativeActualQuestionLayout (m : Fin 5 → ℕ) (s k : ℕ) : NativeQuestionLayout :=
  (nativeActualSeededLayout m s k,List.ofFn (fun i => (nativeAddressBase m i,m i)))

theorem nativeSeededQuestions_actual (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2)) (P : NativeSourceQuestions W el er)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (w : Seed) :
    let _ := searchedExecutableBinaryField h s modulus hm
    let _ := searchedBinaryCharacteristic h s modulus hm
    let _ := ZMod.algebra (BinaryVerifierSymbol h s) 2
    let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
    nativeSeededQuestions P.left P.right
      (nativeActualQuestionLayout m s k,((nativeUniformSeedEquiv k h E) w).val) =
    some (nativeBoolPacket (binaryAlicePacket el er
      (fiveAliceQuestion L (fun u => (W.left u).1) (fun u => (W.right u).1)
        q.1 q.2.1 q.2.2.1 q.2.2.2)),
      nativeBoolPacket (binaryBobPacket (m := m) (s := s) q.1 q.2.1)) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra (BinaryVerifierSymbol h s) 2
  let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
  have hs : s ≤ h := by unfold wireCount; omega
  have hsetup : nativeQuestionSetup
      (nativeActualQuestionLayout m s k,((nativeUniformSeedEquiv k h E) w).val) =
      (E,some (residueBoolWord modulus)) := by
    change nativeLayoutFieldSetup (h,s) = _
    rw [nativeLayoutFieldSetup_counted hs,chargedSearchModulus_exact,hm]
    rfl
  unfold nativeSeededQuestions nativeQuestionPreparedOutput
  rw [hsetup]
  change (nativeParseDrawSeed ((k,h,E),((nativeUniformSeedEquiv k h E) w).val)).elim none _ = _
  rw [nativeParseDrawSeed_actual modulus hm]
  simp only [Option.elim_some]
  change some (nativeQuestionPair P.left P.right
    (nativeTypedQuestionGenInput (m := m) (s := s) modulus q.1 q.2.1 q.2.2.1 q.2.2.2)) = _
  apply congrArg some
  apply Prod.ext
  · change nativeAliceQuestion P.left P.right
      (nativeTypedQuestionGenInput (m := m) (s := s) modulus q.1 q.2.1 q.2.2.1 q.2.2.2) = _
    rw [nativeAliceQuestion_counted W el er P.left P.right P.left_exact P.right_exact]
    rw [chargedBinaryQuestion_exact]
  · exact nativeBobQuestionPayload_typed q.1 q.2.1

end Papers.LowTotalDegree.Tuple
