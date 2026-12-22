import NativeCorollaryFairShortGame
import NativeCorollaryMIPRepeatedBaseMatch
import NativeMIPBaseMatchPerfect
import NativeCorollaryExactAlphabet
import NativeCorollaryBinaryLanguage
import NativeMIPVerifierPredicates

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeHaltingLCSSpecification.Packed

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeMIPFairGame NativeMIPVerifierCode NativeCorollaryCommunication
open NativeCorollaryVerifierCode NativeCorollaryMIPRepeatedBaseMatch
open NativeCorollarySampler NativeActualRootPackets
open NativeRowSyntax

noncomputable section
attribute [local irreducible] outputData tiles marks

theorem lower_gap_protocol {P : List Bool → Prop} (hP : REPred P) :
    ∃ W : Verifier, ∃ gap : ℝ, 0 < gap ∧
      (∃ c d : ℕ, ∀ w, W.questionBits w ≤ c + d * Nat.clog 2 (w.length+2)) ∧
      (∀ w, W.answerBits w = 2) ∧
      ∀ w, (P w → ∃ S₀ : S (data W w), score (data W w) S₀ = 1) ∧
        (¬ P w → value (data W w) ≤ 1-gap/2) := by
  classical
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  obtain ⟨r,c,hr,hH,hLen⟩ := re_halts_fixed_bits hP
  obtain ⟨gap,hgap,h⟩ := ExactAlphabet.unamplifiedCompiler_correct eq es
  let W := lowerVerifier eq es r hr
  refine ⟨W,gap,hgap,lowerVerifier_logarithmic eq es r hr,fun _ => rfl,?_⟩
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
  constructor
  · intro hp
    obtain ⟨d,hd,⟨O⟩⟩ := hY ((hH w).mpr hp)
    obtain ⟨S₀,hS₀⟩ := fairGame_perfect_of_operator
      (layoutOf (rsRuntime eq es r w) _ hfit hsorted)
      (widthOf (rsRuntime eq es r w) _ hfit hsorted) (enumerator (rsRuntime eq es r w)) hd O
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

end
end HaltingLCS.NativeHaltingLCSSpecification.Packed

#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.lower_gap_protocol
#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.re_subset_mipStarOneRoundConstantGap
