import NativeRevisionConsequencesQC
import NativeRevisionQuadraticCore

/-! Every-output commuting-perfect promise for the actual quadratic
fixed compiler, after a polynomial self-program encoding. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesActualQC
open Nat.Partrec (Code)
open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets (RawInput encRaw)
open NativeRowSyntax (FinalWord)
open Papers.LowTotalDegree.BCSHalting NonhyperlinearWireGroup
open QuantumParallelRepetition (entangledValue)
open NonhyperlinearCommutingValue (commutingValue)
open NativeGroupGameSupport (equation code support accept_eq)
open SampledComparisonGame (Answer)
open NativeHaltingLCSSpecification
open NativeRevisionQuadraticFinal

theorem actual_quadratic_every_output_commuting :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∃ c : Code,
      let f : RawInput → List FinalWord := fun p =>
        fixedCompiler k (Encodable.encode c,Nat.pair p.1 p.2)
      ComputableInPolyTime f encRaw (encList NativeRowEmitter.finalEncoding) ∧
      ∀ p, (∀ r ∈ f p, NativeFinalListGame.ValidEncodedRow r) ∧
        ∃ N : Nonempty (Fin (Decoded (f p)).length), let _ := N
        let G := NativeFinalListGame.game (Decoded (f p))
        (halts p → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f p)) d)) ∧
        (¬ halts p → entangledValue G ≤ (9135/10000 : ℝ)) ∧
        commutingValue.{0} G = 1 ∧
        ∃ S : NonhyperlinearMeasurements.Strategy (Fin (Decoded (f p)).length)
          (NativeFinalListGame.Variable (Decoded (f p))) Answer Bool (SolutionGroup (groupRows (f p))),
          NonhyperlinearMeasurements.winProbability G S = 1 := by
  obtain ⟨k₀,hk₀,H⟩ := linmip_halting
  refine ⟨k₀,hk₀,?_⟩
  intro k hk
  let P : ℕ → Prop := fun n => halts (Nat.unpair n)
  have hP : REPred P := Partrec.comp halts_re Computable.unpair
  obtain ⟨c,hc⟩ := re_fixed_commuting_promise hP (fixedCompiler k) (H k hk)
  let g : RawInput → RawInput := fun p => (Encodable.encode c,Nat.pair p.1 p.2)
  have hg : ComputableInPolyTime g encRaw encRaw :=
    (ComputableInPolyTime.const (Encodable.encode c)).prod
      (NativeWindowEnumeration.binaryPair (fst encNat encNat) (snd encNat encNat))
  refine ⟨c,(H k hk).1.comp hg, fun p => ?_⟩
  obtain ⟨hv,N,hy,hno⟩ := (H k hk).2 (g p)
  let _ := N
  let L := fixedCompiler k (g p)
  let G := NativeFinalListGame.game (Decoded L)
  have he : halts (g p) ↔ halts p := by
    simpa [g,P,Nat.unpair_pair] using (hc (Nat.pair p.1 p.2)).1
  have hj : marked (groupRows L) ≠ 1 := (hc (Nat.pair p.1 p.2)).2
  obtain ⟨S,hperfect⟩ := NativeGroupCommuting.perfectIndexed (groupRows L) hj G
    (equation L) (code L) (support L hv) (accept_eq L hv)
  exact ⟨hv,N,fun hn => hy (he.mpr hn),fun hn => hno (hn ∘ he.mp),
    NonhyperlinearCommutingValue.commutingValue_eq_one_of_perfect G S hperfect,S,hperfect⟩
end HaltingLCS.NativeRevisionConsequencesActualQC
#print axioms HaltingLCS.NativeRevisionConsequencesActualQC.actual_quadratic_every_output_commuting
