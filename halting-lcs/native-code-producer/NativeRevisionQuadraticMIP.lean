import NativeRevisionUnamplified
import NativeCorollaryCommunication
import NativeCorollaryMIPWireMatch
import NativeCorollaryMIPLowerCode
import NativeCorollaryBinaryLanguage
import NativeCorollaryFairShortGame
import NativeMIPVerifierPredicates
import NativeCorollaryFairRepetition
import NativeMIPRepeatedMatch
import NativeMIPBaseMatchPerfect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

/-! Actual revised quadratic unamplified protocol and fixed repetition.
The generic verifier, short-game sampler, and repetition are inherited. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
namespace HaltingLCS.NativeRevisionQuadraticMIP

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeLocalTemplates NativeRowEmitter NativeRowSyntax
open NativeCorollaryCommunication NativeCorollaryVerifierCode
open NativeActualRootPackets (RawInput encRaw)
open NativeHaltingLCSSpecification (halts)
open NativeRevisionUnamplified
open NativeRevisionQuadraticCompiler (signedOutput_polytime)
open NativeMIPVerifierCode NativeMIPFairGame NativeMIPRepeatedCodec
open NativeCorollarySampler NativeCorollaryMIPRepeatedBaseMatch
open ConcreteBaseLayout SortedBaseRows
noncomputable section

attribute [local irreducible] NativeQuadraticJoinedCompiler.outputData

/-- Explicit specialization avoids expanding the executable joined packet
while inferring the fixed state/tape equivalences in polynomial composition. -/
theorem fixedSigned_polytime :
    ComputableInPolyTime fixedSigned encRaw encSignedInput :=
  signedOutput_polytime (Fintype.equivFin BinaryPairedPrefix.States)
    (Fintype.equivFin BinaryUniversalPrefix.Tape)

def maxCount (L : ℕ) (x : SignedInput) : ℕ :=
  max (compileCompactBase L x).length (alphabetSize L x)

def questionWidth (L : ℕ) (x : SignedInput) : ℕ := Nat.clog 2 (maxCount L x)

theorem maxCount_polytime (L : ℕ) :
    ComputableInPolyTime (maxCount L) encSignedInput encUnary :=
  unary_max.comp (((length_list rowEncoding).comp (compileCompactBase_polytime L)).prod
    (alphabetSize_polytime L))

theorem questionWidth_polytime (L : ℕ) :
    ComputableInPolyTime (questionWidth L) encSignedInput encUnary :=
  binary_clog_two.comp (unary_to_binary.comp (maxCount_polytime L))

theorem qu_lt_two_pow_width (L : ℕ) (x : SignedInput) (s : ℕ)
    (h : 0 < (compileCompactBase L x).length) :
    (questions (compileCompactBase L x,s)).1 < 2 ^ questionWidth L x ∧
    (questions (compileCompactBase L x,s)).2 < 2 ^ questionWidth L x := by
  have hq := questionIndices_lt L x s h
  have hm : maxCount L x ≤ 2 ^ questionWidth L x := Nat.le_pow_clog (by decide) _
  exact ⟨hq.1.trans_le ((le_max_left _ _).trans hm),
    hq.2.trans_le ((le_max_right _ _).trans hm)⟩

theorem width_logarithmic_wire {α : Type} {e : α ↪ List Bool} (L : ℕ)
    {f : α → SignedInput} (hf : ComputableInPolyTime f e encSignedInput) :
    ∃ c d : ℕ, ∀ p : α, questionWidth L (f p) ≤
      c + d * Nat.clog 2 ((e p).length + 1) := by
  have hmax := (maxCount_polytime L).comp hf
  obtain ⟨c,d,h⟩ := hmax.polyBounded_length.exists_le
  refine ⟨Nat.clog 2 c,d,fun p => ?_⟩
  apply Nat.clog_le_of_le_pow
  rw [pow_add, mul_comm d (Nat.clog 2 ((e p).length + 1)), pow_mul]
  have hp : maxCount L (f p) ≤ c * ((e p).length + 1)^d := by simpa using h p
  exact hp.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))

theorem table_nonempty (p : RawInput) : 0 < (unamplifiedCompiler p).length := by
  obtain ⟨gap,_,h⟩ := unamplifiedCompiler_correct
  obtain ⟨_,_,N,_,_⟩ := h p
  have hh := Nat.zero_lt_of_lt (Classical.choice N).isLt
  simpa [sortAll_size,baseArray] using hh

def verifier (r : List Bool → RawInput) (hr : ComputableInPolyTime r encBits encRaw) : Verifier :=
  makeVerifier (unamplifiedCompiler ∘ r) (fun w => questionWidth 10 (fixedSigned (r w)))
    (unamplifiedCompiler_polytime.comp hr)
    ((questionWidth_polytime 10).comp (fixedSigned_polytime.comp hr))
    (fun w i _ => (qu_lt_two_pow_width 10 (fixedSigned (r w)) i (table_nonempty (r w))).1)
    (fun w i _ => (qu_lt_two_pow_width 10 (fixedSigned (r w)) i (table_nonempty (r w))).2)

theorem verifier_logarithmic (r : List Bool → RawInput) (hr : ComputableInPolyTime r encBits encRaw) :
    ∃ c d : ℕ, ∀ w, (verifier r hr).questionBits w ≤ c + d * Nat.clog 2 (w.length+2) := by
  obtain ⟨c,d,h⟩ := width_logarithmic_wire 10 (fixedSigned_polytime.comp hr)
  refine ⟨c,d,fun w => (h w).trans ?_⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.clog_mono_right 2
  simp

abbrev rsRuntime (r : List Bool → RawInput) (w : Input) := unamplifiedCompiler (r w)

def concreteMatch (r : List Bool → RawInput) (hr : ComputableInPolyTime r encBits encRaw)
    (u : Input) (b : ℕ) (hf : Fits (rowsOf (rsRuntime r u)) b)
    (hs : Sorted (rowsOf (rsRuntime r u))) [Nonempty (Fin (rowsOf (rsRuntime r u)).size)]
    (hx : (rowsOf (rsRuntime r u)).size ≤ questionCount (verifier r hr) u)
    (hy : b ≤ questionCount (verifier r hr) u) :
    NativeMIPRepeatedCodec.Match (verifier r hr) u (short (rsRuntime r u) b hf hs) :=
  matchOfWire (verifier r hr) u (rsRuntime r u) rfl rfl (fun _ => rfl)
    (fun _ _ _ => rfl) b hf hs hx hy

/-- The manuscript's actual unrepeated protocol has two Alice bits and
one Bob bit. The generic padded verifier representation below is only
used to prove class membership, not to inflate this communication. -/
theorem base_to_fair {out : Array ExplicitCompiler.BaseRow} {B : ℕ} {gap : ℝ} {yes : Prop}
    (H : NativeRevisionUnamplified.BasePromise out B gap yes) :
    NativeHaltingLCSSpecification.Packed.FairPromise out gap yes := by
  obtain ⟨hB,hS,N,hY,hN⟩ := H
  refine ⟨B,hB,hS,N,?_,?_⟩
  · intro _ hy
    obtain ⟨d,hd,⟨O⟩⟩ := hY hy
    exact fairGame_perfect_of_operator _ _ _ hd O
  · intro _ hn
    exact fairGame_gap_of_base_gap _ _ _ (hN hn)

theorem cor_mip_short_protocol {P : List Bool → Prop} (hP : REPred P) :
    ∃ (rows : List Bool → Table) (qBits : List Bool → ℕ) (gap : ℝ),
      0 < gap ∧ ComputableInPolyTime rows encBits tableEncoding ∧
      ComputableInPolyTime qBits encBits encUnary ∧
      (∃ c d : ℕ, ∀ w, qBits w ≤ c + d * Nat.clog 2 (w.length+2)) ∧
      (∀ w i, (questions (rows w,i)).1 < 2 ^ qBits w ∧
              (questions (rows w,i)).2 < 2 ^ qBits w) ∧
      (∀ a₀ a₁ b : Bool, (aliceWire (a₀,a₁)).length = 2 ∧ (bobWire b).length = 1) ∧
      (∀ w, NativeHaltingLCSSpecification.Packed.FairPromise
        (sortAll (baseArray (rows w))) gap (P w)) := by
  obtain ⟨r,_,hr,hH,_⟩ := re_halts_fixed_bits hP
  obtain ⟨gap,hgap,h⟩ := unamplifiedCompiler_correct
  refine ⟨unamplifiedCompiler ∘ r,fun w => questionWidth 10 (fixedSigned (r w)),gap,hgap,
    unamplifiedCompiler_polytime.comp hr,
    (questionWidth_polytime 10).comp (fixedSigned_polytime.comp hr),
    verifier_logarithmic r hr,?_,answerWire_exact,?_⟩
  · intro w i
    exact qu_lt_two_pow_width 10 (fixedSigned (r w)) i (table_nonempty (r w))
  · intro w
    change NativeHaltingLCSSpecification.Packed.FairPromise
      (sortAll (baseArray (unamplifiedCompiler (r w)))) gap (P w)
    rw [← propext (hH w)]
    exact base_to_fair (h (r w))


theorem lower_gap_protocol {P : List Bool → Prop} (hP : REPred P) :
    ∃ W : Verifier, ∃ gap : ℝ, 0 < gap ∧
      (∃ c d : ℕ, ∀ w, W.questionBits w ≤ c + d * Nat.clog 2 (w.length+2)) ∧
      (∀ w, W.answerBits w = 2) ∧
      ∀ w, (P w → ∃ S₀ : S (data W w), score (data W w) S₀ = 1) ∧
        (¬ P w → value (data W w) ≤ 1-gap/2) := by
  classical
  obtain ⟨r,_c,hr,hH,_hLen⟩ := re_halts_fixed_bits hP
  obtain ⟨gap,hgap,h⟩ := unamplifiedCompiler_correct
  let W := verifier r hr
  refine ⟨W,gap,hgap,verifier_logarithmic r hr,fun _ => rfl,?_⟩
  intro w
  obtain ⟨hfit,hsorted,hN,hY,hNo⟩ := h (r w)
  let _ := hN
  let _ : Nonempty (Fin (alphabetSize 10 (fixedSigned (r w)))) :=
    ⟨ConcreteBaseLayout.varAt _ _ hfit (Classical.choice hN) 0⟩
  have hq : maxCount 10 (fixedSigned (r w)) ≤ questionCount W w := by
    change maxCount 10 (fixedSigned (r w)) ≤ 2 ^ Nat.clog 2 (maxCount 10 (fixedSigned (r w)))
    exact Nat.le_pow_clog (by decide) _
  have hb₁ : (rowsOf (rsRuntime r w)).size ≤ questionCount W w := by
    rw [rowsOf_size]
    change (NativeLocalTemplates.compileCompactBase 10 (fixedSigned (r w))).length ≤ questionCount W w
    exact (le_max_left _ _).trans hq
  have hb₂ : alphabetSize 10 (fixedSigned (r w)) ≤ questionCount W w :=
    (le_max_right _ _).trans hq
  let M := concreteMatch r hr w _ hfit hsorted hb₁ hb₂
  constructor
  · intro hp
    obtain ⟨d,hd,⟨O⟩⟩ := hY ((hH w).mpr hp)
    obtain ⟨S₀,hS₀⟩ := fairGame_perfect_of_operator
      (layoutOf (rsRuntime r w) _ hfit hsorted)
      (widthOf (rsRuntime r w) _ hfit hsorted) (enumerator (rsRuntime r w)) hd O
    exact M.perfect S₀ hS₀
  · intro hp
    have hNo' := hNo (fun hh => hp ((hH w).mp hh))
    rw [M.value_eq]
    exact fairGame_gap_of_base_gap _ _ _ hNo'

theorem re_subset_mipStarOneRoundConstantGap {P : List Bool → Prop} (hP : REPred P) :
    MIPStarOneRoundConstantGap P := by
  obtain ⟨V,g,hg,_,_,h⟩ := lower_gap_protocol hP
  have he : max (0:ℝ) (1-g/2) < 1 := max_lt zero_lt_one (by linarith)
  obtain ⟨t,ht,h1⟩ := exists_rat_btwn he
  have ht0 : (0:ℝ) < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hn : 0 ≤ t.num := Rat.num_nonneg.mpr (show 0 ≤ t by exact_mod_cast ht0.le)
  have hb : ((t.num.toNat : ℕ) : ℝ) / t.den = (t : ℝ) := by
    rw [Rat.cast_def]
    have hc : (t.num.toNat : ℝ) = (t.num : ℝ) := calc
      _ = ((t.num.toNat : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ = _ := congrArg (fun i : ℤ => (i : ℝ)) (Int.toNat_of_nonneg hn)
    rw [hc]
  have hd : 0 < t.den := t.den_pos
  have hlt : t.num.toNat < t.den := by
    have hreal := (div_lt_iff₀ (show (0:ℝ) < t.den by exact_mod_cast hd)).mp (hb.trans_lt h1)
    norm_num at hreal
    exact_mod_cast hreal
  refine ⟨V,t.num.toNat,t.den,hd,hlt,fun w => ⟨(h w).1,fun hp => ?_⟩⟩
  rw [hb]
  exact ((h w).2 hp).trans_lt (lt_of_le_of_lt (le_max_right _ _) ht)


theorem re_subset_mipStarOneRound {P : List Bool → Prop} (hP : REPred P) :
    MIPStarOneRound P := by
  classical
  obtain ⟨r,_,hr,hH,_⟩ := re_halts_fixed_bits hP
  obtain ⟨gap,hgap,h⟩ := unamplifiedCompiler_correct
  obtain ⟨k,_,hAmp⟩ := NativeHaltingLCSSpecification.Packed.fixed_half_repetition_for_short_games gap hgap
  let W := verifier r hr
  refine ⟨repeatVerifier W k,?_⟩
  intro w
  obtain ⟨hfit,hsorted,hN,hY,hNo⟩ := h (r w)
  let _ := hN
  let _ : Nonempty (Fin (alphabetSize 10 (fixedSigned (r w)))) :=
    ⟨ConcreteBaseLayout.varAt _ _ hfit (Classical.choice hN) 0⟩
  have hq : maxCount 10 (fixedSigned (r w)) ≤ questionCount W w := by
    change maxCount 10 (fixedSigned (r w)) ≤ 2 ^ Nat.clog 2 (maxCount 10 (fixedSigned (r w)))
    exact Nat.le_pow_clog (by decide) _
  have hb₁ : (rowsOf (rsRuntime r w)).size ≤ questionCount W w := by
    rw [rowsOf_size]
    change (NativeLocalTemplates.compileCompactBase 10 (fixedSigned (r w))).length ≤ questionCount W w
    exact (le_max_left _ _).trans hq
  have hb₂ : alphabetSize 10 (fixedSigned (r w)) ≤ questionCount W w :=
    (le_max_right _ _).trans hq
  let M := concreteMatch r hr w _ hfit hsorted hb₁ hb₂
  let R := M.repeated k
  constructor
  · intro hp
    obtain ⟨d,hd,⟨O⟩⟩ := hY ((hH w).mpr hp)
    obtain ⟨S₀,hS₀⟩ := fairGame_perfect_of_operator
      (layoutOf (rsRuntime r w) _ hfit hsorted)
      (widthOf (rsRuntime r w) _ hfit hsorted) (enumerator (rsRuntime r w)) hd O
    let T := PerfectRepetition.repeatedStrategy S₀ k
    have ht : T.winProbability = 1 := PerfectRepetition.repeatedStrategy_perfect S₀ hS₀ k
    rw [R.value_eq]
    have hv : 1 ≤ entangledValue ((short (rsRuntime r w) _ hfit hsorted).repeat k) :=
      le_csSup (winProbabilities_bddAbove _) ⟨T,ht⟩
    exact (show (2 : ℝ) / 3 ≤ 1 by norm_num).trans hv
  · intro hp
    have hNo' := hNo (fun hh => hp ((hH w).mp hh))
    rw [R.value_eq]
    exact hAmp _ (fairGame_gap_of_base_gap _ _ _ hNo')


end
end HaltingLCS.NativeRevisionQuadraticMIP
#print axioms HaltingLCS.NativeRevisionQuadraticMIP.cor_mip_short_protocol
#print axioms HaltingLCS.NativeRevisionQuadraticMIP.lower_gap_protocol
#print axioms HaltingLCS.NativeRevisionQuadraticMIP.re_subset_mipStarOneRoundConstantGap
#print axioms HaltingLCS.NativeRevisionQuadraticMIP.re_subset_mipStarOneRound
