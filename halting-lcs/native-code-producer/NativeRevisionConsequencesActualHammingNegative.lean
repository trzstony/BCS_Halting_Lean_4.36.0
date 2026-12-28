import NativeRevisionConsequencesActualTraceNegative
import NativeRevisionConsequencesTraceHammingList

set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesActualHammingNegative
open Classical Matrix QuantumParallelRepetition
open ExplicitCompiler OrderedEmitValue
open NativeHaltingLCSSpecification (halts Decoded)
open NativeRevisionQuadraticFinal
open NativeActualRootPackets (RawInput)
open NativeRevisionConsequencesActualTraceNegative
open NativeRevisionConsequencesTraceHammingList NativeRevisionConsequencesTraceHammingMatrix
noncomputable section

theorem actual_quadratic_hamming_negative (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∀ p : RawInput, ¬ halts p →
      let out := Decoded (fixedCompiler k p)
      ∃ N' : Nonempty (Fin out.length), let _ := N'
      ∀ {N : Type} [Fintype N] [Nonempty N] (A : Name → Equiv.Perm N) (J : Equiv.Perm N),
        hamming 1 J / 2 - ε ≤ ∑ i : Fin out.length, (out.length : ℝ)⁻¹ *
          hamming (A (out[i.val]'i.isLt).a * (A (out[i.val]'i.isLt).b * A (out[i.val]'i.isLt).c))
            (if (out[i.val]'i.isLt).rhs then J else 1) := by
  obtain ⟨k₀,hk₀,H⟩ := actual_quadratic_trilinear_negative ε hε
  refine ⟨k₀,hk₀,?_⟩
  intro k hk p hp
  let out := Decoded (fixedCompiler k p)
  obtain ⟨hv,hn,_,htrace⟩ := H k hk p hp
  let _ := hn
  refine ⟨hn,?_⟩
  dsimp only
  intro N _ _ A J
  apply trace_to_hamming out ?_ ε A J htrace
  intro i s
  have hi : i.val < (fixedCompiler k p).length := by simpa [out,Decoded] using i.isLt
  have hvalid := hv ((fixedCompiler k p)[i.val]'hi) (List.getElem_mem _)
  simpa [out,Decoded] using NativeFinalListGame.literal_slot_of_valid _ hvalid s
end
end HaltingLCS.NativeRevisionConsequencesActualHammingNegative
#print axioms HaltingLCS.NativeRevisionConsequencesActualHammingNegative.actual_quadratic_hamming_negative
