import NativeGridBoundedResidual
import NativeGridLiteralProgram
import NativeGridLiteralValid
import NativeGridREConjunction
import NativeHaltingPromiseCertificate

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace HaltingLCS.NativeHaltingLCSSpecification

open NativeGridFeasibility GridGame.FixedGame
open NativeGridFeasibility.LiteralWire
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)
open QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes

def boundedCertificate (t : ℚ) (p : List FinalWord × ℕ) : Prop :=
  validNonempty p.1 = true ∧ Fails (emittedProgram t (p.1,p.2,p.2))

theorem boundedCertificate_re (t : ℚ) : REPred (boundedCertificate t) := by
  have hc : Computable (fun p : List FinalWord × ℕ => validNonempty p.1) :=
    (validNonempty_rec.comp Primrec.fst).to_comp
  have he : REPred (fun p : List FinalWord × ℕ => Fails (emittedProgram t (p.1,p.2,p.2))) :=
    Partrec.comp (emittedFails_re t) (Primrec.fst.pair (Primrec.snd.pair Primrec.snd)).to_comp
  exact re_and_bool hc he

theorem boundedSuccess_no_iff_fails (L : List FinalWord) (D : ℕ) (t : ℚ)
    (hL : ∀ r ∈ L, NativeFinalListGame.ValidEncodedRow r)
    [Nonempty (Fin (Decoded L).length)] :
    ¬ BoundedSuccess L D (t : ℝ) ↔ Fails (emittedProgram t (L,D,D)) := by
  have hd : ∀ r ∈ (request (L,D,D)).1,
      r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2.1 ∧ r.2.1 ≠ r.2.2.1 :=
    numeric_rows_distinct L hL
  exact (not_congr (boundedSuccess_iff_zero L D t hL)).trans
    (emittedProgram_exact t (L,D,D) hd)

theorem boundedCertificate_sound (t : ℚ) (L : List FinalWord) (D : ℕ) :
    BoundedSuccess L D (t : ℝ) → ¬ boundedCertificate t (L,D) := by
  intro hs hc
  obtain ⟨hv, hn⟩ := (validNonempty_iff L).mp hc.1
  have hL : ∀ r ∈ L, NativeFinalListGame.ValidEncodedRow r := hv
  let _ : Nonempty (Fin (Decoded L).length) := ⟨⟨0,by simpa [Decoded] using hn⟩⟩
  exact ((boundedSuccess_no_iff_fails L D t hL).mpr hc.2) hs

theorem boundedCertificate_complete (t : ℚ) (ht : (9135/10000 : ℝ) < (t : ℝ))
    (f : RawInput → List FinalWord) (hf : Correct f) (p : RawInput) (D : ℕ)
    (hn : ¬ halts p) : boundedCertificate t (f p,D) := by
  obtain ⟨hL,N,_,hgap⟩ := hf.2 p
  let _ := N
  have hlen : 0 < (f p).length := by
    obtain ⟨i⟩ := N
    simpa [Decoded] using Nat.zero_lt_of_lt i.isLt
  refine ⟨(validNonempty_iff (f p)).mpr ⟨hL,hlen⟩, ?_⟩
  apply (boundedSuccess_no_iff_fails (f p) D t hL).mp
  rintro ⟨N',T,_,_,hwin⟩
  have he := le_csSup (winProbabilities_bddAbove (NativeFinalListGame.game (Decoded (f p))))
    (show T.winProbability ∈ Set.range Strategy.winProbability from ⟨T,rfl⟩)
  exact (not_le_of_gt ht) (hwin.trans (he.trans (hgap hn)))

/-- Size of the shared state. No computable bound in the bit length of the
actual explicitly listed system can suffice for all halting outputs. -/
theorem shared_state_size_corollary (t : ℚ)
    (ht : (9135/10000 : ℝ) < (t : ℝ)) (_ht1 : t < 1)
    (f : RawInput → List FinalWord) (hf : Correct f) :
    ¬ ∃ D : ℕ → ℕ, Computable D ∧ ∀ p, halts p →
      BoundedSuccess (f p) (D (FinalBitLength (f p))) (t : ℝ) :=
  no_computable_bound_of_gap_certificate (t : ℝ) f hf (boundedCertificate_re t)
    (boundedCertificate_sound t) (boundedCertificate_complete t ht f hf)

theorem verified_shared_state_size_corollary :
    ∃ f : RawInput → List FinalWord, Correct f ∧
      ∀ t : ℚ, (9135/10000 : ℝ) < (t : ℝ) → t < 1 →
        ¬ ∃ D : ℕ → ℕ, Computable D ∧ ∀ p, halts p →
          BoundedSuccess (f p) (D (FinalBitLength (f p))) (t : ℝ) := by
  obtain ⟨f,hf⟩ := theorem_1_1
  exact ⟨f,hf,fun t ht h1 => shared_state_size_corollary t ht h1 f hf⟩

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.shared_state_size_corollary
#print axioms HaltingLCS.NativeHaltingLCSSpecification.verified_shared_state_size_corollary
