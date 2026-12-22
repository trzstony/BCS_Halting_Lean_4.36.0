import NativeRootKernelChecks
import NativeKernelRealDrawLaw
import Papers.LowTotalDegree.BCSHalting.CVYBitConditionalLaw

/-! Lossless, bit-polynomial replacement of an explicit rational coordinate
law by its half-mixture with the uniform law. Original expected losses
increase by at most a factor two when transferred from the positive law. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace HaltingLCS.NativeStandaloneLawSmoothing

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac LabelRecord encLabelRecord
  mix mix_polytime mix_den_pos mix_exact)
open HaltingLCS.NativeKernelRealDrawLaw (value)
open HaltingLCS.NativeRootKernelChecks (Input encInput labels compileInput)
open Papers.LowTotalDegree.BCSHalting.CVY (bitRealExpect)
open scoped BigOperators

def smoothFraction (n : ℕ) (w : Fraction) : Fraction :=
  mix (w.1,w.2,n,true)

theorem smoothFraction_polytime :
    ComputableInPolyTime (fun p : ℕ × Fraction => smoothFraction p.1 p.2)
      (encPair encNat encFrac) encFrac := by
  let n := fst encNat encFrac
  let w := snd encNat encFrac
  have h : ComputableInPolyTime (fun p : ℕ × Fraction => (p.2.1,p.2.2,p.1,true))
      (encPair encNat encFrac) NativeRootMassArithmetic.encMix :=
    w.fst'.prod (w.snd'.prod (n.prod (const true)))
  exact mix_polytime.comp h

theorem smoothFraction_num_pos {n : ℕ} {w : Fraction} (hw : 0 < w.2) :
    0 < (smoothFraction n w).1 := by
  change 0 < w.1 * n + 1 * w.2
  omega

theorem smoothFraction_den_pos {n : ℕ} {w : Fraction} (hn : 0 < n) (hw : 0 < w.2) :
    0 < (smoothFraction n w).2 :=
  mix_den_pos (w.1,w.2,n,true) hw hn

theorem smoothFraction_value {n : ℕ} {w : Fraction} (hn : 0 < n) (hw : 0 < w.2) :
    value (smoothFraction n w) = (value w + 1 / (n : ℝ)) / 2 := by
  have h := mix_exact (w.1,w.2,n,true) hw hn
  change ((smoothFraction n w).1 : ℚ) / (smoothFraction n w).2 =
    (((w.1 : ℚ) / w.2) + (if true = true then 1 / (n : ℚ) else 0)) / 2 at h
  simp only [ite_true] at h
  change ((smoothFraction n w).1 : ℝ) / (smoothFraction n w).2 =
    (((w.1 : ℝ) / w.2) + 1 / (n : ℝ)) / 2
  simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using
    congrArg (fun t : ℚ => (t : ℝ)) h

def smoothInput (x : Input) : Input :=
  (x.1,x.2.map fun r => (r.1,smoothFraction x.2.length r.2))

theorem smoothInput_polytime : ComputableInPolyTime smoothInput encInput encInput := by
  let xs := snd encUnary (encList encLabelRecord)
  let first := fst encInput encLabelRecord
  let second := snd encInput encLabelRecord
  have hn := unary_to_binary.comp ((length_list encLabelRecord).comp (xs.comp first))
  have hs := smoothFraction_polytime.comp (hn.prod second.snd')
  have hmap := mapWithInput (f := fun (x : Input) (r : LabelRecord) =>
    (r.1,smoothFraction x.2.length r.2)) xs (second.fst'.prod hs)
  exact (fst encUnary (encList encLabelRecord)).prod hmap

theorem smoothInput_labels (x : Input) : labels (smoothInput x) = labels x := by
  simp only [labels,smoothInput,List.map_map,Function.comp_def]

theorem smoothInput_weights (x : Input) :
    (compileInput (smoothInput x)).2 =
      x.2.map (fun r => smoothFraction x.2.length r.2) := by
  simp only [compileInput,smoothInput,List.map_map,Function.comp_def]

noncomputable section

theorem value_nonneg (w : Fraction) : 0 ≤ value w := by
  unfold value
  positivity

def fractionLaw {n : ℕ} (w : Fin n → Fraction) (hw : ∑ i, value (w i) = 1) : PMF (Fin n) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (value (w i))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => value_nonneg (w i)), hw, ENNReal.ofReal_one])

theorem fractionLaw_real {n : ℕ} (w : Fin n → Fraction) (hw : ∑ i, value (w i) = 1) (i : Fin n) :
    (fractionLaw w hw i).toReal = value (w i) := by
  rw [fractionLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (value_nonneg (w i))]

theorem smooth_sum {n : ℕ} (hn : 0 < n) (w : Fin n → Fraction) (hw : ∑ i, value (w i) = 1)
    (hden : ∀ i, 0 < (w i).2) :
    ∑ i, value (smoothFraction n (w i)) = 1 := by
  simp only [smoothFraction_value hn (hden _)]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hw, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp; ring

theorem expect_le_twice {n : ℕ} (hn : 0 < n) (w : Fin n → Fraction)
    (hw : ∑ i, value (w i) = 1) (hden : ∀ i, 0 < (w i).2)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    bitRealExpect (fractionLaw w hw) f ≤
      2 * bitRealExpect (fractionLaw (fun i => smoothFraction n (w i)) (smooth_sum hn w hw hden)) f := by
  unfold bitRealExpect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [fractionLaw_real, fractionLaw_real, smoothFraction_value hn (hden i)]
  have h := mul_nonneg (show 0 ≤ (1 : ℝ) / n by positivity) (hf i)
  nlinarith [h]

end
end HaltingLCS.NativeStandaloneLawSmoothing

#print axioms HaltingLCS.NativeStandaloneLawSmoothing.smoothInput_polytime
#print axioms HaltingLCS.NativeStandaloneLawSmoothing.smoothInput_labels
#print axioms HaltingLCS.NativeStandaloneLawSmoothing.smoothInput_weights
#print axioms HaltingLCS.NativeStandaloneLawSmoothing.smoothFraction_num_pos
#print axioms HaltingLCS.NativeStandaloneLawSmoothing.smoothFraction_den_pos
#print axioms HaltingLCS.NativeStandaloneLawSmoothing.smooth_sum
#print axioms HaltingLCS.NativeStandaloneLawSmoothing.expect_le_twice
