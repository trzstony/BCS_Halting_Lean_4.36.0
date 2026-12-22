module

public import Papers.LowTotalDegree.TupleNativeAnswerSoundness
import Mathlib.Tactic

/-! Push the perfect supported strategy onto the actual emitted packet
alphabet using the audited original question decoders. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram Finset DiagonalSampling Matrix EndToEnd
  StrategyMatrix Cslib.Quantum
open scoped ComplexOrder

variable {m : Fin 5 → ℕ} {s k : ℕ} {ι A B X Y : Type}
  [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B]

local notation "L" => canonicalFiveLayout m s
local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Pt" => Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s
local notation "U" => BinaryWord (Fin k)
local notation "Q" => FiveQuestion L U X Y Bits
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)
local notation "Reply" => FiveAnswer Bits h (4 * h)
local notation "Values" => (AnswerIndex h → Bits)

theorem nativeBoolPacket_toBinary (l : List (ZMod 2)) :
    (nativeBoolPacket l).map boolBinary = l := by
  have he : (boolBinary : Bool → ZMod 2) ∘ nativeFieldBit = id := by
    funext x
    exact boolBinary.apply_symm_apply x
  simp only [nativeBoolPacket,List.map_map,he,List.map_id_fun,id_eq]

set_option maxHeartbeats 900000 in
-- The field symbols and POVMs are dependent on public dimensions.
/-- On every supported private tape, a perfect original strategy gives a
perfect native wire strategy with the same projectivity, copy consistency
and supported-pair commutation. -/
theorem native_answer_reduction_completeness (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (dl : List (ZMod 2) → Option X) (dr : List (ZMod 2) → Option Y)
    (hl : ∀ x, dl (el x) = some x) (hr : ∀ y, dr (er y) = some y)
    (Qs : NativeSourceQuestions W el er) (P : NativeClauseProgram W)
    (accept : U → A → B → Prop) (C : AnswerCircuit L (fun u => (W.circuit u).1) accept)
    (modulus : Vector (ZMod 2) (E + 1)) (hm : searchBinaryModulus E = some modulus)
    (widths_pos : ∀ i, 1 ≤ m i) (ψ : EuclideanSpace ℂ (ι × ι))
    (M₀ : X → POVM A ι) (N₀ : Y → POVM B ι)
    (hM₀ : ∀ x, IsProjPOVM (M₀ x)) (hN₀ : ∀ y, IsProjPOVM (N₀ y))
    (hC₁ : ∀ x a, CopyConsistent (coeff ψ) ((M₀ x).effect a))
    (hC₂ : ∀ y b, CopyConsistent (coeff ψ) ((N₀ y).effect b))
    (hComm : ∀ u a b, Commute ((M₀ (W.left u).1).effect a) ((N₀ (W.right u).1).effect b))
    (hPerfect : ∀ u a b, ¬accept u a b →
      ((M₀ (W.left u).1).kronecker (N₀ (W.right u).1)).prob ψ (a, b) = 0) :
    ∃ (M : List Bool → POVM Reply ι) (N : List Bool → POVM Values ι),
      (∀ q, IsProjPOVM (M q)) ∧ (∀ u, IsProjPOVM (N u)) ∧
      ∀ w : Seed, ∃ r : NativeQuestionPair,
        nativeSeededQuestions Qs.left Qs.right
          (nativeActualQuestionLayout m s k,((nativeUniformSeedEquiv k h E) w).val) = some r ∧
        (∀ a b, CopyConsistent (coeff ψ) ((M r.1).effect a) ∧
          CopyConsistent (coeff ψ) ((N r.2).effect b) ∧
          Commute ((M r.1).effect a) ((N r.2).effect b)) ∧
        pr ψ (M r.1) (N r.2)
          (fun a b => ¬nativeSeededVerifier P.gen
            (nativeActualSeededLayout m s k,((nativeUniformSeedEquiv k h E) w).val,
              nativeBoolPacket (binaryAliceReplyPacket a),
              nativeBoolPacket (binaryBobReplyPacket b)) = true) = 0 := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  let G := fun u => (W.circuit u).1
  let L₁ := fun u => (W.left u).1
  let L₂ := fun u => (W.right u).1
  obtain ⟨M, N, hM, hN, hC, hPerfectNative⟩ := searched_answer_reduction_completeness
    G L₁ L₂ accept C modulus hm widths_pos ψ M₀ N₀ hM₀ hN₀ hC₁ hC₂ hComm hPerfect
  let M' (r : List Bool) := M ((parseBinaryAlicePacket dl dr (r.map boolBinary)).getD (.dummy 7))
  let N' (r : List Bool) :=
    let q := (parseBinaryBobPacket (m := m) (s := s) (k := k) (r.map boolBinary)).getD (0,0)
    N q.1 q.2
  refine ⟨M', N', fun _ => hM _, fun _ => hN _ _, fun w => ?_⟩
  let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
  let qa := fiveAliceQuestion L L₁ L₂ q.1 q.2.1 q.2.2.1 q.2.2.2
  let r := nativeOriginalQuestionWords W el er modulus hm q
  refine ⟨r, nativeSeededQuestions_actual W el er Qs modulus hm w, ?_⟩
  have ha : M' r.1 = M qa := by
    change M ((parseBinaryAlicePacket dl dr
      ((nativeBoolPacket (binaryAlicePacket el er qa)).map boolBinary)).getD (.dummy 7)) = _
    rw [nativeBoolPacket_toBinary]
    rw [parseBinaryAlicePacket_actual L₁ L₂ dl dr el er hl hr]
    rfl
  have hb : N' r.2 = N q.1 q.2.1 := by
    change N ((parseBinaryBobPacket (m := m) (s := s) (k := k)
      ((nativeBoolPacket (binaryBobPacket (m := m) (s := s) q.1 q.2.1)).map boolBinary)
      ).getD (0,0)).1 ((parseBinaryBobPacket (m := m) (s := s) (k := k)
      ((nativeBoolPacket (binaryBobPacket (m := m) (s := s) q.1 q.2.1)).map boolBinary)
      ).getD (0,0)).2 = _
    rw [nativeBoolPacket_toBinary,parseBinaryBobPacket_encode]
    rfl
  rw [ha,hb]
  refine ⟨hC q.1 q.2.1 q.2.2.1 q.2.2.2, ?_⟩
  have hc (a : Reply) (b : Values) :
      nativeSeededVerifier P.gen
        (nativeActualSeededLayout m s k,((nativeUniformSeedEquiv k h E) w).val,
          nativeBoolPacket (binaryAliceReplyPacket a),nativeBoolPacket (binaryBobReplyPacket b)) =
        searchedBinaryWireVerifier G q.1 q.2.1 q.2.2.1 q.2.2.2 a b := by
    rw [nativeActualSeededLayout,nativeSeededVerifier_actual W P modulus hm w,
      chargedBinaryAcceptOnPackets_encode,chargedBinaryDraw_eq_with W modulus hm]
    simp only [Option.map_some,Option.getD_some,chargedBinaryDrawWith_exact W modulus hm]
    rfl
  simp_rw [hc]
  exact hPerfectNative q.1 q.2.1 q.2.2.1 q.2.2.2

end Papers.LowTotalDegree.Tuple
