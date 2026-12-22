module

public import Papers.LowTotalDegree.TupleNativeAnswerRank
import Mathlib.Tactic

/-! A local-parser pushforward from arbitrary finite raw reply alphabets
to the actual native answer verifier, on the original physical spaces. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram Finset Matrix EndToEnd
open StrategyMatrix DiagonalSampling Cslib.Quantum
open BCSHalting.RecoveryDistance (prob_map prob_mono)
open scoped ComplexOrder

variable {m : Fin 5 → ℕ} {s k : ℕ} {ι κ A B X Y RA RB : Type}

local notation "L" => canonicalFiveLayout m s
local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "U" => BinaryWord (Fin k)
local notation "Raw" => NativeUniformTape (3 + (k + (h*E + h*E)))
local notation "Reply" => FiveAnswer Bits h (4 * h)
local notation "Values" => (AnswerIndex h → Bits)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Alice's parser is local to her own reply. A malformed reply becomes dummy. -/
def nativeLocalAliceReadout (a : List Bool) : Reply :=
  (parseBinaryAliceReply (m := m) (s := s) (a.map boolBinary)).getD .dummy

/-- Bob's parser is local to his own reply. A malformed reply becomes zero. -/
def nativeLocalBobReadout (b : List Bool) : Values :=
  (parseBinaryBobReply (m := m) (s := s) (b.map boolBinary)).getD 0

set_option maxHeartbeats 800000 in
-- Project the actual two-phase protocol on its decision component.
theorem nativeAnswerRawTape_accept_exact (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (w : Raw) (a b : List (ZMod 2)) :
    (nativeAnswerProtocol Qs.left Qs.right P.gen
      (nativeActualQuestionLayout m s k, w.val, nativeBoolPacket a, nativeBoolPacket b)).2 =
    chargedBinaryAcceptOnPackets W ((nativeUniformSeedEquiv k h E).symm w) a b := by
  have hw := congrArg Subtype.val ((nativeUniformSeedEquiv k h E).apply_symm_apply w)
  have he := congrArg Prod.snd (nativeAnswerProtocol_actual W el er Qs P modulus hm
    ((nativeUniformSeedEquiv k h E).symm w) a b)
  simpa only [hw] using he

set_option maxHeartbeats 800000 in
-- Compare both serializations in the exact native acceptance function.
/-- Every raw pair accepted by the literal protocol remains accepted after
its independent local readouts are serialized as typed replies. -/
theorem nativeRawAccepted_readout (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (w : Raw) (a b : List Bool)
    (ha : (nativeAnswerProtocol Qs.left Qs.right P.gen
      (nativeActualQuestionLayout m s k, w.val, a, b)).2 = true) :
    (nativeAnswerProtocol Qs.left Qs.right P.gen
      (nativeActualQuestionLayout m s k, w.val,
        nativeBoolPacket (binaryAliceReplyPacket (m := m) (s := s)
          (nativeLocalAliceReadout (m := m) (s := s) a)),
        nativeBoolPacket (binaryBobReplyPacket (m := m) (s := s)
          (nativeLocalBobReadout (m := m) (s := s) b)))).2 = true := by
  have hRaw := nativeAnswerRawTape_accept_exact W el er Qs P modulus hm w
    (a.map boolBinary) (b.map boolBinary)
  rw [nativeBoolPacket_fromBool, nativeBoolPacket_fromBool, ha] at hRaw
  rw [nativeAnswerRawTape_accept_exact W el er Qs P modulus hm,
    chargedBinaryAcceptOnPackets_encode]
  cases hpa : parseBinaryAliceReply (m := m) (s := s) (a.map boolBinary) with
  | none =>
    have he : true = false := by simpa only [chargedBinaryAcceptOnPackets, hpa] using hRaw
    cases he
  | some al =>
    cases hpb : parseBinaryBobReply (m := m) (s := s) (b.map boolBinary) with
    | none =>
      have he : true = false := by simpa only [chargedBinaryAcceptOnPackets, hpa, hpb] using hRaw
      cases he
    | some bo =>
      simp only [chargedBinaryAcceptOnPackets, hpa, hpb] at hRaw
      simpa only [nativeLocalAliceReadout, nativeLocalBobReadout, hpa, hpb, Option.getD_some]
        using hRaw.symm

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype RA] [Fintype RB]

/-- Rejection of the actual native two-phase protocol. The finite label
sets can spell arbitrary Boolean words, including malformed words. -/
noncomputable def nativeRawAnswerRejection (ρ : Density) (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (rawA : RA → List Bool) (rawB : RB → List Bool)
    (M : List Bool → POVM RA ι) (N : List Bool → POVM RB κ) : ℝ :=
  avg univ fun w : Raw =>
    let r := (nativeSeededQuestions Qs.left Qs.right
      (nativeActualQuestionLayout m s k, w.val)).getD ([], [])
    MixedBlock.prob ρ (M r.1) (N r.2) (fun a b =>
      ¬(nativeAnswerProtocol Qs.left Qs.right P.gen
        (nativeActualQuestionLayout m s k, w.val, rawA a, rawB b)).2 = true)

set_option maxHeartbeats 800000 in
-- Expand the actual reply predicate inside the same private-tape average.
/-- Local outcome merging cannot increase rejection and leaves the density
and both local spaces unchanged. -/
theorem nativeRawAnswerRejection_readout_le (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    {ρ : Density} (hρ : ρ.PosSemidef)
    (rawA : RA → List Bool) (rawB : RB → List Bool)
    (M : List Bool → POVM RA ι) (N : List Bool → POVM RB κ) :
    nativeAnswerRejection ρ W el er Qs P
      (fun q => mapOutcome (nativeLocalAliceReadout (m := m) (s := s) ∘ rawA) (M q))
      (fun q => mapOutcome (nativeLocalBobReadout (m := m) (s := s) ∘ rawB) (N q)) ≤
      nativeRawAnswerRejection ρ W el er Qs P rawA rawB M N := by
  unfold nativeAnswerRejection nativeRawAnswerRejection
  apply avg_mono
  intro w _
  dsimp only
  rw [prob_map hρ]
  apply prob_mono hρ
  intro a b hTyped hRaw
  exact hTyped (nativeRawAccepted_readout W el er Qs P modulus hm w (rawA a) (rawB b) hRaw)

private theorem nativeRawAnswerConstant_nonneg : 0 ≤ answerReductionConstant := by
  unfold answerReductionConstant BCSHalting.sharpBlockConstant
  positivity

variable [Fintype A] [Fintype B] [Finite X] [Finite Y]

/-- The actual native protocol has the sharp same-state extraction bound
even for arbitrary finite raw Boolean reply alphabets. -/
theorem native_raw_answer_reduction_soundness (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (accept : U → A → B → Prop) (C : AnswerCircuit L (fun u => (W.circuit u).1) accept)
    (a₀ : A) (b₀ : B)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (rawA : RA → List Bool) (rawB : RB → List Bool)
    (M : List Bool → POVM RA ι) (N : List Bool → POVM RB κ) :
    ∃ M₀ : X → POVM A ι, ∃ N₀ : Y → POVM B κ,
      avg univ (fun u => MixedBlock.prob ρ (M₀ (W.left u).1) (N₀ (W.right u).1)
        (fun a b => ¬accept u a b)) ≤
        answerReductionConstant * nativeRawAnswerRejection ρ W el er Qs P rawA rawB M N := by
  obtain ⟨M₀, N₀, he⟩ := native_answer_reduction_soundness W el er Qs P accept C a₀ b₀ modulus hm
    hρ hρ1 (fun q => mapOutcome (nativeLocalAliceReadout (m := m) (s := s) ∘ rawA) (M q))
    (fun q => mapOutcome (nativeLocalBobReadout (m := m) (s := s) ∘ rawB) (N q))
  exact ⟨M₀, N₀, he.trans (mul_le_mul_of_nonneg_left
    (nativeRawAnswerRejection_readout_le W el er Qs P modulus hm hρ rawA rawB M N)
    nativeRawAnswerConstant_nonneg)⟩

set_option maxHeartbeats 800000 in
-- Instantiate extraction at each original pure-state realization.
/-- The literal native raw game satisfies the same least-Schmidt-rank
comparison and the same exact threshold as the typed verifier. -/
theorem native_raw_answer_reduction_rank (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (accept : U → A → B → Prop) (C : AnswerCircuit L (fun u => (W.circuit u).1) accept)
    (a₀ : A) (b₀ : B)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (rawA : RA → List Bool) (rawB : RB → List Bool)
    (δ : ℝ) (_hδ : answerReductionConstant * δ ≤ 1) :
    minSchmidtRank (fun _ _ ψ M N => avg univ (fun u =>
      pr ψ (M (W.left u).1) (N (W.right u).1) (fun a b => ¬accept u a b)))
      (1 - answerReductionConstant * δ) ≤
    minSchmidtRank (X := List Bool) (Y := List Bool) (A := RA) (B := RB)
      (fun _ _ ψ M N =>
        nativeRawAnswerRejection (pureStateDensity ψ) W el er Qs P rawA rawB M N) (1 - δ) := by
  apply minSchmidtRank_transfer _ _ answerReductionConstant δ nativeRawAnswerConstant_nonneg
  intro n₀ m₀ ψ M N hψ
  obtain ⟨M₀, N₀, hs⟩ := native_raw_answer_reduction_soundness W el er Qs P accept C a₀ b₀
    modulus hm (pureStateDensity_pos ψ) (pureStateDensity_trace ψ hψ) rawA rawB M N
  exact ⟨M₀, N₀, by simpa only [pureStateDensity_prob] using hs⟩

end Papers.LowTotalDegree.Tuple
