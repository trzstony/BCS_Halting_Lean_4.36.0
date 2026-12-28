import NativeGroupGameSupport
import NativeGroupCommuting
import NativeHaltingLCSGroupModel
import NativeHaltingDecisionCore
import NativeHaltingLCSComputability
import NativeRevisionConsequencesDiagonalCore

/-! Uniform commuting-operator promise via a parameterized self-code
diagonal. This uses the actual emitted list and the existing solution-group
proof; no oracle deciding the marked group word is required. -/
set_option autoImplicit false
namespace HaltingLCS.NativeHaltingLCSSpecification
open Nat.Partrec (Code)
open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets (RawInput encRaw)
open NativeRowSyntax (FinalWord)
open Papers.LowTotalDegree.BCSHalting NonhyperlinearWireGroup
open QuantumParallelRepetition (entangledValue)
open NonhyperlinearCommutingValue (commutingValue)
open NativeGroupGameSupport (equation code support accept_eq)
open SampledComparisonGame (Answer)

open NativeRevisionConsequencesDiagonalCore

private theorem marked_killed_re (f : RawInput → List FinalWord)
    (hf : Correct f) :
    REPred (fun p => marked (groupRows (f p)) = 1) := by
  let g : RawInput → List NonhyperlinearWireGroup.W × NonhyperlinearWireGroup.W :=
    fun p => (NonhyperlinearWireGroup.words (groupRows (f p)), NonhyperlinearWireGroup.J)
  have hg : Computable g :=
    (NonhyperlinearWireGroup.words_rec.to_comp.comp
      (groupRows_rec.to_comp.comp (compiler_computable hf))).pair (Computable.const _)
  have h : REPred (fun p => NonhyperlinearDiagonal.Kills (g p).1 (g p).2) :=
    Partrec.comp NonhyperlinearDiagonal.kills_re hg
  exact h.of_eq fun p => (finiteJ_killed_iff (groupRows (f p))).symm

/-- The recursion theorem supplies one fixed program which simulates the
original semidecision and the search for a proof that its emitted J is 1. -/
theorem re_fixed_commuting_promise {P : ℕ → Prop} (hP : REPred P)
    (f : RawInput → List FinalWord) (hf : Correct f) :
    ∃ c : Code, ∀ n : ℕ,
      let p : RawInput := (Encodable.encode c,n)
      let L := f p
      (halts p ↔ P n) ∧ marked (groupRows L) ≠ 1 := by
  let K : Code × ℕ → Prop := fun z => marked (groupRows (f (Encodable.encode z.1,z.2))) = 1
  have hK : REPred K := Partrec.comp (marked_killed_re f hf)
    ((Computable.encode.comp Computable.fst).pair Computable.snd)
  have hyes (c : Code) (n : ℕ) (h : (c.eval n).Dom) : ¬ K (c,n) := by
    let p : RawInput := (Encodable.encode c,n)
    have hh : halts p := by simpa [p,halts,Denumerable.ofNat_encode] using h
    obtain ⟨_,_,hy,_⟩ := hf.2 p
    obtain ⟨d,hd,⟨S⟩⟩ := hy hh
    exact mark_survives_literal (f p) hd S
  obtain ⟨c,hc⟩ := uniform_no_bad hP hK hyes
  refine ⟨c,fun n => ?_⟩
  simpa [halts, Denumerable.ofNat_encode,K] using hc n

/-- Every output has a perfect commuting strategy, including negative
inputs. The same deterministic bit-polynomial compiler gives literal
three-distinct-variable rows, positive finite operator solutions and the
earlier 0.9135 entangled bound. -/
theorem commuting_promise_reHard_nat {P : ℕ → Prop} (hP : REPred P)
    (f : RawInput → List FinalWord) (hf : Correct f) :
    ∃ f : ℕ → List FinalWord,
      ComputableInPolyTime f encNat (encList NativeRowEmitter.finalEncoding) ∧
      ∀ n, (∀ r ∈ f n, NativeFinalListGame.ValidEncodedRow r) ∧
        ∃ N : Nonempty (Fin (Decoded (f n)).length), let _ := N
        let G := NativeFinalListGame.game (Decoded (f n))
        (P n → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f n)) d)) ∧
        (¬ P n → entangledValue G ≤ (9135/10000 : ℝ)) ∧
        commutingValue.{0} G = 1 ∧
        ∃ S : NonhyperlinearMeasurements.Strategy (Fin (Decoded (f n)).length)
          (NativeFinalListGame.Variable (Decoded (f n))) Answer Bool (SolutionGroup (groupRows (f n))),
          NonhyperlinearMeasurements.winProbability G S = 1 := by
  obtain ⟨c,hc⟩ := re_fixed_commuting_promise hP f hf
  let g : ℕ → RawInput := fun n => (Encodable.encode c,n)
  have hg : ComputableInPolyTime g encNat encRaw :=
    (ComputableInPolyTime.const (Encodable.encode c)).prod ComputableInPolyTime.id'
  refine ⟨f ∘ g,hf.1.comp hg, fun n => ?_⟩
  obtain ⟨hv,N,hy,hno⟩ := hf.2 (g n)
  let _ := N
  let L := f (g n)
  let G := NativeFinalListGame.game (Decoded L)
  obtain ⟨he,hj⟩ := hc n
  obtain ⟨S,hperfect⟩ := NativeGroupCommuting.perfectIndexed (groupRows L) hj G
    (equation L) (code L) (support L hv) (accept_eq L hv)
  exact ⟨hv,N,fun hn => hy (he.mpr hn),fun hn => hno (hn ∘ he.mp),
    NonhyperlinearCommutingValue.commutingValue_eq_one_of_perfect G S hperfect,S,hperfect⟩

/-- The actual machine/input binary-natural pair, not only a fixed language,
has a polynomial-time map with a perfect commuting strategy on every
output. The payload pairing uses the existing verified binary implementation. -/
theorem commuting_promise_machine_input (compiler : RawInput → List FinalWord) (hcompiler : Correct compiler) :
    ∃ f : RawInput → List FinalWord,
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
  let P : ℕ → Prop := fun n => halts (Nat.unpair n)
  have hP : REPred P := Partrec.comp halts_re Computable.unpair
  obtain ⟨f,hf,H⟩ := commuting_promise_reHard_nat hP compiler hcompiler
  let g : RawInput → ℕ := fun p => Nat.pair p.1 p.2
  have hg : ComputableInPolyTime g encRaw encNat :=
    NativeWindowEnumeration.binaryPair (fst encNat encNat) (snd encNat encNat)
  refine ⟨f ∘ g,hf.comp hg,fun p => ?_⟩
  simpa [Function.comp_apply,g,P,Nat.unpair_pair] using H (g p)

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.re_fixed_commuting_promise
#print axioms HaltingLCS.NativeHaltingLCSSpecification.commuting_promise_reHard_nat

#print axioms HaltingLCS.NativeHaltingLCSSpecification.commuting_promise_machine_input
