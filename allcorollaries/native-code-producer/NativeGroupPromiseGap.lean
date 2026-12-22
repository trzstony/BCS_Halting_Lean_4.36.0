import NativeHaltingLCSVerified

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeHaltingLCSSpecification
open Matrix Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (value)
open HaltingLCSCodeNamedPresentation (realExpect realExpect_eq_sum_of_support)
open SlofstraSixRows (hsDistance)
open NativeActualRootPackets (RawInput)
open NativeFinitePresentationAlphabet (Alphabet liftRows liftMarker)
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section

variable {nq ns : ℕ}
variable {eq : BinaryPairedPrefix.States ≃ Fin nq}
variable {es : BinaryUniversalPrefix.Tape ≃ Fin ns}

theorem uniform_relator_gap_of_weighted
    (evidence : ∀ p, RuntimeEvidence eq es p)
    (h : WeightedPresentationSpec evidence) :
    ∃ α : ℚ, 0 < α ∧ ∀ p : RawInput,
      let X := outputData eq es p
      ¬ halts p → ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
        (u : Alphabet X → unitary (Matrix D D ℂ)),
        (∀ w ∈ (liftRows X).map Prod.fst, hsDistance (value u w) 1 ≤ (α : ℝ)) →
        hsDistance (value u (liftMarker X)) 1 < 1/2 := by
  classical
  obtain ⟨_,δ,hδ,hgap⟩ := h
  obtain ⟨α,hα,hαδ⟩ := exists_rat_btwn (Real.sqrt_pos.2 hδ)
  refine ⟨α, by exact_mod_cast hα, ?_⟩
  intro p
  dsimp only
  intro hn D iD iDec iNE u hall
  by_contra! hu
  obtain ⟨_,hs,_,_,_,hg⟩ := hgap p
  let ν := finiteWeightedLaw (evidence p)
  let c : List (Alphabet (outputData eq es p) × Bool) → ℝ :=
    fun w => hsDistance (value u w) 1 ^ 2
  let s := ((liftRows (outputData eq es p)).map Prod.fst).toFinset
  have hsub : ∀ w ∈ ν.support, w ∈ s := by
    intro w hw
    exact List.mem_toFinset.mpr ((hs w).1 hw)
  have hbound : realExpect ν c ≤ (α : ℝ)^2 := by
    have hmass : (∑ w ∈ s, (ν w).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun w _ => ν.apply_ne_top w)]
      have he0 : (∑' w, ν w) = ∑ w ∈ s, ν w := by
        apply tsum_eq_sum
        intro w hw
        by_contra hnz
        exact hw (hsub w ((PMF.mem_support_iff ν w).mpr hnz))
      have he : (∑ w ∈ s, ν w) = 1 := he0.symm.trans (PMF.tsum_coe ν)
      simp [he]
    have hconst : realExpect ν (fun _ => (α : ℝ)^2) = (α : ℝ)^2 := by
      rw [realExpect_eq_sum_of_support ν _ s hsub, ← Finset.sum_mul, hmass, one_mul]
    rw [← hconst,
      realExpect_eq_sum_of_support ν c s hsub,
      realExpect_eq_sum_of_support ν (fun _ => (α : ℝ)^2) s hsub]
    refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hn0 : 0 ≤ hsDistance (value u w) 1 := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ hn0 (hall w (List.mem_toFinset.mp hw)) _
  have hstrict : (α : ℝ)^2 < δ := by
    calc
      (α : ℝ)^2 < (Real.sqrt δ)^2 := pow_lt_pow_left₀ hαδ hα.le (by decide)
      _ = δ := Real.sq_sqrt hδ.le
  exact (not_lt_of_ge (hg hn u hu)) (hbound.trans_lt hstrict)

open Turing.MultiTapeTM ComputableInPolyTime
open NativeCodeScopedTags (encName)
open NativeCodeWeightedJoin (encWord encRow encRows)
open NativeActualRootPackets (encRaw)

theorem erase_output_weights_polytime :
    ComputableInPolyTime
      (fun p : RawInput =>
        let x := outputData eq es p
        (NativeFinitePresentationAlphabet.supportNames x, x.1.map Prod.fst, x.2))
      encRaw (encPair (encList encName) (encPair (encList (encWord encName)) (encWord encName))) := by
  have h := presentation_with_inventory_polytime (eq := eq) (es := es)
  have hrow := h.snd'.fst'
  have hmarker := h.snd'.snd'
  have erase : ComputableInPolyTime
      (fun z : _ × NativeCodeWeightedJoin.WeightedRow _ => z.2.1)
      (encPair (encWord encName) (encRow encName)) (encWord encName) :=
    (fst (encWord encName) (encPair encNat encNat)).comp (snd (encWord encName) (encRow encName))
  exact h.fst'.prod ((mapWith erase hmarker hrow).prod hmarker)

theorem group_promise_reduction (evidence : ∀ p, RuntimeEvidence eq es p)
    (h : WeightedPresentationSpec evidence) :
    ∃ α : ℚ, 0 < α ∧ ∀ p : RawInput,
      let X := outputData eq es p
      (∀ w ∈ (liftRows X).map Prod.fst, w.length ≤ 5) ∧
      (∃ a : Alphabet X, liftMarker X = [(a,false)]) ∧
      (halts p → ∃ (G : Type) (_ : Group G) (_ : Finite G)
        (f : PresentedGroup (finiteRelators (eq := eq) (es := es) p) →* G),
        Function.Surjective f ∧ f (finiteMarker (eq := eq) (es := es) p) ≠ 1) ∧
      (¬ halts p → ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
        (u : Alphabet X → unitary (Matrix D D ℂ)),
        (∀ w ∈ (liftRows X).map Prod.fst, hsDistance (value u w) 1 ≤ (α : ℝ)) →
        hsDistance (value u (liftMarker X)) 1 < 1/2) := by
  obtain ⟨α,hα,ha⟩ := uniform_relator_gap_of_weighted evidence h
  obtain ⟨_,_,_,hg⟩ := h
  refine ⟨α,hα,fun p => ?_⟩
  obtain ⟨_,hs,hlen,hm,hpos,_⟩ := hg p
  exact ⟨fun w hw => hlen w ((hs w).mpr hw),hm,hpos,ha p⟩



end
end HaltingLCS.NativeHaltingLCSSpecification
#print axioms HaltingLCS.NativeHaltingLCSSpecification.uniform_relator_gap_of_weighted

#print axioms HaltingLCS.NativeHaltingLCSSpecification.erase_output_weights_polytime

#print axioms HaltingLCS.NativeHaltingLCSSpecification.group_promise_reduction
