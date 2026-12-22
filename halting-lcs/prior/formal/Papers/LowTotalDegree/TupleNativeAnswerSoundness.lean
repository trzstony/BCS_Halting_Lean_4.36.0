module

public import Papers.LowTotalDegree.TupleNativeAnswerProtocol
public import Papers.LowTotalDegree.TupleComposedBinaryVerifier
import Mathlib.Tactic

/-! Soundness of the native protocol after changing the strategy's question
labels to their actual binary packets. The state and constant are unchanged. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram Finset DiagonalSampling Matrix Cslib.Quantum
open scoped ComplexOrder

variable {m : Fin 5 → ℕ} {s k : ℕ} {ι κ A B X Y : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "L" => canonicalFiveLayout m s
local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s
local notation "U" => BinaryWord (Fin k)
local notation "Q" => FiveQuestion L U X Y Bits
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)
local notation "Raw" => NativeUniformTape (3 + (k + (h*E + h*E)))
local notation "Reply" => FiveAnswer Bits h (4 * h)
local notation "Values" => (AnswerIndex h → Bits)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- A strategy may depend only on the emitted binary questions. Typed
responses use the literal audited serialization before native verification. -/
noncomputable def nativeAnswerRejection (ρ : Density) (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (M : List Bool → POVM Reply ι) (N : List Bool → POVM Values κ) : ℝ :=
  avg univ fun w : Raw =>
    let r := (nativeSeededQuestions Qs.left Qs.right
      (nativeActualQuestionLayout m s k,w.val)).getD ([],[])
    MixedBlock.prob ρ (M r.1) (N r.2) (fun a b =>
      ¬nativeSeededVerifier P.gen (nativeActualSeededLayout m s k,w.val,
        nativeBoolPacket (binaryAliceReplyPacket a),nativeBoolPacket (binaryBobReplyPacket b))
        = true)

set_option maxHeartbeats 800000 in
-- The POVMs and the native decision both carry the full field-coordinate encoding.
theorem nativeAnswerRejection_exact (ρ : Density) (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (M : List Bool → POVM Reply ι) (N : List Bool → POVM Values κ) :
    nativeAnswerRejection ρ W el er Qs P M N =
      composedBinaryReject ρ W modulus hm
        (fun q => M (nativeBoolPacket (binaryAlicePacket el er q)))
        (fun u z => N (nativeBoolPacket (binaryBobPacket (m := m) (s := s) u z))) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  unfold nativeAnswerRejection composedBinaryReject
  rw [← scheduler_uniform_equiv (nativeUniformSeedEquiv k h E)]
  apply congrArg (avg (univ : Finset Seed))
  funext w
  dsimp only
  rw [nativeSeededQuestions_actual W el er Qs modulus hm w,chargedBinaryDrawWith_exact W modulus hm]
  simp only [Option.getD_some]
  congr 1
  funext a b
  rw [nativeActualSeededLayout,nativeSeededVerifier_actual W P modulus hm w,
    chargedBinaryAcceptOnPackets_encode]

variable [Fintype A] [Fintype B]

set_option maxHeartbeats 800000 in
-- The outcome types are nested finite field-coordinate functions.
/-- Same-state extraction for the actual native verifier under the explicit
native source procedures, with the manuscript's exact rejection multiplier. -/
theorem native_answer_reduction_soundness (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (accept : U → A → B → Prop) (C : AnswerCircuit L (fun u => (W.circuit u).1) accept)
    (a₀ : A) (b₀ : B)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : List Bool → POVM Reply ι) (N : List Bool → POVM Values κ)
    [Finite X] [Finite Y] :
    ∃ M₀ : X → POVM A ι, ∃ N₀ : Y → POVM B κ,
      avg univ (fun u => MixedBlock.prob ρ (M₀ (W.left u).1) (N₀ (W.right u).1)
        (fun a b => ¬accept u a b)) ≤
        answerReductionConstant * nativeAnswerRejection ρ W el er Qs P M N := by
  rw [nativeAnswerRejection_exact ρ W el er Qs P modulus hm]
  exact composedBinary_answer_soundness W accept C a₀ b₀ modulus hm hρ hρ1
    (fun q => M (nativeBoolPacket (binaryAlicePacket el er q)))
    (fun u z => N (nativeBoolPacket (binaryBobPacket (m := m) (s := s) u z)))

end Papers.LowTotalDegree.Tuple
