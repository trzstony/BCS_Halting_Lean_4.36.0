import NativeGridSharedStateCorollary
import NativeRevisionConsequencesGrowthCore
import NativeRevisionConsequencesDiagonalCore

/-! Eventual, rather than merely non-computable, witness growth. We use
the existing exact bounded-infeasibility certificates and a fixed-point
program whose test also examines the *next* output length. -/
set_option autoImplicit false
namespace HaltingLCS.NativeHaltingLCSSpecification

open Nat.Partrec (Code)
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)

open NativeRevisionConsequencesGrowthCore

private theorem boundedSuccess_mono (L : List FinalWord) (a : ℝ)
    {d D : ℕ} (hd : d ≤ D) : BoundedSuccess L d a → BoundedSuccess L D a := by
  rintro ⟨N,T,hA,hB,hwin⟩
  exact ⟨N,T,hA.trans hd,hB.trans hd,hwin⟩

/-- For every computable B and every sufficiently large n, there is a
positive output of bit-length at most n for which no strategy with both
dimensions at most B(n) reaches the given threshold. Equivalently, the
cumulative maximal minimum witness dimension eventually exceeds B. -/
theorem shared_state_eventual_growth (t : ℚ)
    (ht : (9135/10000 : ℝ) < (t : ℝ))
    (f : RawInput → List FinalWord) (hf : Correct f)
    (B : ℕ → ℕ) (hB : Computable B) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p : RawInput,
      halts p ∧ FinalBitLength (f p) ≤ n ∧
        ¬ BoundedSuccess (f p) (B n) (t : ℝ) := by
  let U (z : Code × ℕ) : RawInput := (Encodable.encode z.1,z.2)
  have hU : Computable U := (Computable.encode.comp Computable.fst).pair Computable.snd
  let R (z : Code × ℕ) := f (U z)
  let witness (L : List FinalWord) (D : ℕ) := BoundedSuccess L D (t : ℝ)
  have hR : Computable R := (compiler_computable hf).comp hU
  have hnegative (c : Code) (n D : ℕ) (h : ¬ (Code.eval c n).Dom) :
      boundedCertificate t (R (c,n),D) := by
    apply boundedCertificate_complete t ht f hf (U (c,n)) D
    simpa [halts,U,Denumerable.ofNat_encode] using h
  obtain ⟨N,H⟩ := eventual_witness_gap R hR FinalBitLength finalBitLength_computable
    witness (fun L d D h => boundedSuccess_mono L (t : ℝ) h)
    (boundedCertificate t) (boundedCertificate_re t)
    (boundedCertificate_sound t) hnegative B hB
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨c,m,hh,hl,hfail⟩ := H n hn
  refine ⟨U (c,m),?_,hl,hfail⟩
  simpa [halts,U,Denumerable.ofNat_encode] using hh

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.shared_state_eventual_growth
