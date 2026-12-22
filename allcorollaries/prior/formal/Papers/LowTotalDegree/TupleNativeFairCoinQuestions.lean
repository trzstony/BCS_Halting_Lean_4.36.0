module

public import Papers.LowTotalDegree.TupleNativeFairCoinSampler
public import Papers.LowTotalDegree.TupleNativeAnswerProtocol
import Mathlib.Tactic

/-! Exact coupling of the strict fair-coin sampler and the verifier, retaining
the original private tape across question and reply phases. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram Cslib Cslib.Probability

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)

/-- Exact initial-state law: the same hidden tape used to construct both
question words is retained for the final decision. -/
theorem nativeRandomQuestionState_exact (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2)) (Q : NativeSourceQuestions W el er)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus) :
    let _ := searchedExecutableBinaryField h s modulus hm
    let _ := searchedBinaryCharacteristic h s modulus hm
    let _ := ZMod.algebra Bits 2
    ProbComp.eval (nativeRandomQuestionState Q.left Q.right (nativeActualQuestionLayout m s k)) =
    (PMF.uniformOfFintype Seed).map (fun w =>
      let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
      (some (nativeOriginalQuestionWords W el er modulus hm q),
        ((nativeUniformSeedEquiv k h E) w).val)) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  rw [nativeRandomQuestionState,ProbComp.eval_map,BitString.eval_sampleList,
    nativeQuestionCoinCount_actual,nativeUniformList_eq_seed,PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype Seed).map)
  funext w
  exact congrArg (fun obs => (obs,((nativeUniformSeedEquiv k h E) w).val))
    (nativeSeededQuestions_actual W el er Q modulus hm w)

/-- Strict fair-coin question generation realizes the exact original joint
law, rather than only the two marginal distributions. -/
theorem nativeRandomQuestions_exact (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2)) (Q : NativeSourceQuestions W el er)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus) :
    ProbComp.eval (nativeRandomQuestions Q.left Q.right (nativeActualQuestionLayout m s k)) =
    (PMF.uniformOfFintype (FiveDraw (BinaryWord (Fin k)) Bits h)).map
      (fun q => some (nativeOriginalQuestionWords W el er modulus hm q)) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  rw [nativeRandomQuestions,ProbComp.eval_map,BitString.eval_sampleList,
    nativeQuestionCoinCount_actual,nativeUniformList_eq_seed,PMF.map_comp]
  rw [← PMF.uniformOfFintype_map_equiv (fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm)),
    PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype Seed).map)
  funext w
  exact nativeSeededQuestions_actual W el er Q modulus hm w

/-- Mathematical interaction with arbitrary reply words formed from the two
emitted packets. The acceptance phase reads the retained private tape. -/
noncomputable def nativeFairCoinProtocol (left right : List Bool → List Bool)
    (gen : List Bool → List NativeRawClauseGate) (a b : List Bool → List (ZMod 2))
    (p : NativeQuestionLayout) : ProbComp NativeProtocolOutput :=
  (fun q =>
    let r := q.1.getD ([],[])
    (q.1,nativeSeededVerifier gen (p.1,q.2,nativeBoolPacket (a r.1),nativeBoolPacket (b r.2)))) <$>
    nativeRandomQuestionState left right p

/-- The original question / transmitted reply / decision experiment is
unchanged when run by the strict fair-coin sampler and native verifier. -/
theorem nativeFairCoinProtocol_exact (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Q : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (a b : List Bool → List (ZMod 2)) :
    let _ := searchedExecutableBinaryField h s modulus hm
    let _ := searchedBinaryCharacteristic h s modulus hm
    let _ := ZMod.algebra Bits 2
    ProbComp.eval (nativeFairCoinProtocol Q.left Q.right P.gen a b
      (nativeActualQuestionLayout m s k)) =
    (PMF.uniformOfFintype Seed).map (fun w =>
      let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
      let r := nativeOriginalQuestionWords W el er modulus hm q
      (some r,chargedBinaryAcceptOnPackets W w (a r.1) (b r.2))) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  rw [nativeFairCoinProtocol,ProbComp.eval_map,nativeRandomQuestionState_exact W el er Q modulus hm,
    PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype Seed).map)
  funext w
  let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
  let r := nativeOriginalQuestionWords W el er modulus hm q
  change (some r,nativeSeededVerifier P.gen (nativeActualSeededLayout m s k,
    ((nativeUniformSeedEquiv k h E) w).val,nativeBoolPacket (a r.1),nativeBoolPacket (b r.2))) = _
  exact congrArg (fun a => (some r,a))
    (nativeSeededVerifier_actual W P modulus hm w (a r.1) (b r.2))

end Papers.LowTotalDegree.Tuple
