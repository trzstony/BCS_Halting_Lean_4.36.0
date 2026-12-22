import NativeCorollaryMIPRepeatedBaseMatch
import NativeCorollaryExactAlphabet
import NativeCorollaryBinaryLanguage
import NativeMIPBaseMatchValue
import NativeMIPVerifierPredicates
import NativeCorollaryFairRepetition
import NativeMIPRepeatedMatch

/-! The conventional fixed-gap class lower inclusion, after fixed
independent repetitions. The unrepeated answer budget is recorded
separately in cor_mip_short_protocol. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4300
namespace HaltingLCS.NativeHaltingLCSSpecification.Packed
open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeMIPFairGame NativeMIPVerifierCode NativeMIPRepeatedCodec
open NativeCorollaryCommunication NativeCorollaryVerifierCode
open NativeCorollaryMIPRepeatedBaseMatch NativeCorollarySampler NativeActualRootPackets NativeRowSyntax
noncomputable section
attribute [local irreducible] outputData tiles marks

theorem re_subset_mipStarOneRound {P : List Bool → Prop} (hP : REPred P) :
    MIPStarOneRound P := by
  classical
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  obtain ⟨r,_,hr,hH,_⟩ := re_halts_fixed_bits hP
  obtain ⟨gap,hgap,h⟩ := ExactAlphabet.unamplifiedCompiler_correct eq es
  obtain ⟨k,_,hAmp⟩ := fixed_half_repetition_for_short_games gap hgap
  let W := lowerVerifier eq es r hr
  refine ⟨repeatVerifier W k,?_⟩
  intro w
  obtain ⟨hfit,hsorted,hN,hY,hNo⟩ := h (r w)
  let _ := hN
  let _ : Nonempty (Fin (alphabetSize 10 (SignedOutput eq es (r w)))) :=
    ⟨ConcreteBaseLayout.varAt _ _ hfit (Classical.choice hN) 0⟩
  have hq : maxCount 10 (SignedOutput eq es (r w)) ≤ questionCount W w := by
    change maxCount 10 (SignedOutput eq es (r w)) ≤ 2 ^ Nat.clog 2 (maxCount 10 (SignedOutput eq es (r w)))
    exact Nat.le_pow_clog (by decide) _
  have hb₁ : (rowsOf (rsRuntime eq es r w)).size ≤ questionCount W w := by
    rw [rowsOf_size]
    change (NativeLocalTemplates.compileCompactBase 10 (SignedOutput eq es (r w))).length ≤ questionCount W w
    exact (le_max_left _ _).trans hq
  have hb₂ : alphabetSize 10 (SignedOutput eq es (r w)) ≤ questionCount W w :=
    (le_max_right _ _).trans hq
  let M := concreteMatch eq es r hr w _ hfit hsorted hb₁ hb₂
  let R := M.repeated k
  constructor
  · intro hp
    obtain ⟨d,hd,⟨O⟩⟩ := hY ((hH w).mpr hp)
    obtain ⟨S₀,hS₀⟩ := fairGame_perfect_of_operator
      (layoutOf (rsRuntime eq es r w) _ hfit hsorted)
      (widthOf (rsRuntime eq es r w) _ hfit hsorted) (enumerator (rsRuntime eq es r w)) hd O
    let T := PerfectRepetition.repeatedStrategy S₀ k
    have ht : T.winProbability = 1 := PerfectRepetition.repeatedStrategy_perfect S₀ hS₀ k
    rw [R.value_eq]
    have hv : 1 ≤ entangledValue ((short (rsRuntime eq es r w) _ hfit hsorted).repeat k) :=
      le_csSup (winProbabilities_bddAbove _) ⟨T,ht⟩
    exact (show (2 : ℝ) / 3 ≤ 1 by norm_num).trans hv
  · intro hp
    have hNo' := hNo (fun hh => hp ((hH w).mp hh))
    rw [R.value_eq]
    exact hAmp _ (fairGame_gap_of_base_gap _ _ _ hNo')

end
end HaltingLCS.NativeHaltingLCSSpecification.Packed

#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.re_subset_mipStarOneRound
