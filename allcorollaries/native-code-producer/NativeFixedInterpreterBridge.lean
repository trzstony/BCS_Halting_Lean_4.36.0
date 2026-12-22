import NativeHaltingLCSVerified

/-! A fixed interpreter avoids encoding a variable program as a structural
`Nat.Partrec.Code` index. The machine descriptor and input are binary naturals;
only two ordinary binary pairing operations (one in the original compiler)
and a fixed constant prefix are charged to the reduction. -/
set_option autoImplicit false

namespace HaltingLCS.NativeFixedInterpreterBridge

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeActualRootPackets (RawInput encRaw)
open NativeWindowEnumeration (binaryPair)
open NativeRowSyntax (FinalWord)
open NativeHaltingLCSSpecification

def raw (c : Nat.Partrec.Code) (p : ℕ × ℕ) : RawInput :=
  (Encodable.encode c, Nat.pair p.1 p.2)

theorem raw_polytime (c : Nat.Partrec.Code) :
    ComputableInPolyTime (raw c) encRaw encRaw := by
  change ComputableInPolyTime _ (encPair encNat encNat) (encPair encNat encNat)
  exact (const (Encodable.encode c)).prod (binaryPair (fst encNat encNat) (snd encNat encNat))

theorem raw_halts (c : Nat.Partrec.Code) (p : ℕ × ℕ) :
    halts (raw c p) ↔ (c.eval (Nat.pair p.1 p.2)).Dom := by
  simp [halts, raw, Denumerable.ofNat_encode]

theorem theorem_for_fixed_interpreter (evalTable : ℕ →. ℕ)
    (h : Nat.Partrec evalTable) :
    ∃ f : (ℕ × ℕ) → List FinalWord,
      ComputableInPolyTime f encRaw (encList NativeRowEmitter.finalEncoding) ∧
      ∀ p,
        (∀ r ∈ f p, NativeFinalListGame.ValidEncodedRow r) ∧
        ∃ N : Nonempty (Fin (Decoded (f p)).length), let _ := N
        ((evalTable (Nat.pair p.1 p.2)).Dom →
          ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f p)) d)) ∧
        (¬ (evalTable (Nat.pair p.1 p.2)).Dom →
          entangledValue (NativeFinalListGame.game (Decoded (f p))) ≤ (9135/10000 : ℝ)) := by
  obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.mp h
  obtain ⟨f, ht, hf⟩ := theorem_1_1
  refine ⟨f ∘ raw c, ht.comp (raw_polytime c), ?_⟩
  intro p
  simpa only [Function.comp_apply, raw_halts] using hf (raw c p)

end HaltingLCS.NativeFixedInterpreterBridge

#print axioms HaltingLCS.NativeFixedInterpreterBridge.theorem_for_fixed_interpreter
