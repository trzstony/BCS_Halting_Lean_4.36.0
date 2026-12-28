import NativeRevisionConsequencesGrowth
import NativeRevisionQuadraticCore

set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesActualGrowth
open NativeRevisionQuadraticFinal NativeRevisionCompilerAssembly
open NativeHaltingLCSSpecification
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)
open Nat.Partrec (Code)
open QuantumParallelRepetition
open NativeRevisionConsequencesGrowthCore

private theorem boundedCertificate_complete_9134 (t : ℚ)
    (ht : (9134/10000 : ℝ) < (t : ℝ)) (f : RawInput → List FinalWord)
    (hf : CorrectOutput f) (p : RawInput) (D : ℕ) (hn : ¬ halts p) :
      boundedCertificate t (f p,D) := by
  obtain ⟨hL,N,_,hgap⟩ := hf.2 p
  let _ := N
  have hlen : 0 < (f p).length := by
    obtain ⟨i⟩ := N
    simpa [Decoded] using Nat.zero_lt_of_lt i.isLt
  refine ⟨(NativeGridFeasibility.LiteralWire.validNonempty_iff (f p)).mpr ⟨hL,hlen⟩, ?_⟩
  apply (boundedSuccess_no_iff_fails (f p) D t hL).mp
  rintro ⟨N',T,_,_,hwin⟩
  have he := le_csSup (winProbabilities_bddAbove (NativeFinalListGame.game (Decoded (f p))))
    (show T.winProbability ∈ Set.range Strategy.winProbability from ⟨T,rfl⟩)
  exact (not_le_of_gt ht) (hwin.trans (he.trans (hgap hn)))

theorem actual_quadratic_eventual_growth (t : ℚ)
    (ht : (9134/10000 : ℝ) < (t : ℝ))
    (B : ℕ → ℕ) (hB : Computable B) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∃ N : ℕ, ∀ n ≥ N, ∃ p : RawInput,
      halts p ∧ FinalBitLength (fixedCompiler k p) ≤ n ∧
        ¬ BoundedSuccess (fixedCompiler k p) (B n) (t : ℝ) := by
  obtain ⟨k₀,hk₀,H⟩ := theorem_1_revised
  refine ⟨k₀,hk₀,?_⟩
  intro k hk
  let U (z : Code × ℕ) : RawInput := (Encodable.encode z.1,z.2)
  have hU : Computable U := (Computable.encode.comp Computable.fst).pair Computable.snd
  let R (z : Code × ℕ) := fixedCompiler k (U z)
  let witness (L : List FinalWord) (D : ℕ) := BoundedSuccess L D (t : ℝ)
  have hR : Computable R := (compiler_computable (f := fixedCompiler k)
    ⟨(H k hk).1,fun p => by
      obtain ⟨hv,N,hy,hn⟩ := (H k hk).2 p
      exact ⟨hv,N,hy,fun hp => (hn hp).trans (by norm_num)⟩⟩).comp hU
  have hnegative (c : Code) (n D : ℕ) (h : ¬ (Code.eval c n).Dom) :
      boundedCertificate t (R (c,n),D) := by
    apply boundedCertificate_complete_9134 t ht (fixedCompiler k) (H k hk) (U (c,n)) D
    simpa [halts,U,Denumerable.ofNat_encode] using h
  obtain ⟨N,HH⟩ := eventual_witness_gap R hR FinalBitLength finalBitLength_computable
    witness (fun L d D h => by
      rintro ⟨N',T,hA,hB,hwin⟩
      exact ⟨N',T,hA.trans h,hB.trans h,hwin⟩)
    (boundedCertificate t) (boundedCertificate_re t)
    (boundedCertificate_sound t) hnegative B hB
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨c,m,hh,hl,hfail⟩ := HH n hn
  refine ⟨U (c,m),?_,hl,hfail⟩
  simpa [halts,U,Denumerable.ofNat_encode] using hh
end HaltingLCS.NativeRevisionConsequencesActualGrowth
#print axioms HaltingLCS.NativeRevisionConsequencesActualGrowth.actual_quadratic_eventual_growth
