import NativeConcreteKernelSetup
import NativeCVYLines
import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSizeCounts

/-! Admissions for enumerating the *actual* residue field: reuse the
manuscript grid estimates at the identical field order. The unary budget
is a fixed polynomial in the length of the explicitly listed input. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option exponentiation.threshold 4096

namespace HaltingLCS.NativeKernelResources
open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernelSetup
open Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler.Chosen

def budget (n : ℕ) : ℕ := sizeBase n ^ 80

theorem budget_polytime : ComputableInPolyTime budget encUnary encUnary := by
  have h : ComputableInPolyTime sizeBase encUnary encUnary :=
    (unary_mul' (const 2) kernelN_polytime).of_enc_eq (fun _ => rfl)
  exact (unary_pow 80).comp h

theorem rank_exact (n : ℕ) : fieldWidth (kernelTarget n) = fieldRank n := by
  have ht : 2 ≤ kernelTarget n := by
    rw [← native_target_exact]
    exact qMin_gt n
  unfold fieldWidth fieldRank qMin
  rw [max_eq_right ht, native_target_exact]

theorem actual_order (n : ℕ) :
    fieldOrder (kernelTarget n) = Fintype.card (Field n) := by
  rw [fieldOrder, rank_exact, fieldCard]

theorem admits (n d : ℕ) (hd : d ≤ kernelM n + kernelM n + 2) :
    2 ^ (fieldWidth (kernelTarget n) * d) ≤ budget n := by
  rw [pow_mul, ← fieldOrder, actual_order]
  exact (Nat.pow_le_pow_right Fintype.card_pos hd).trans (field_ambient_size n)

def profile (p : ℕ × Bool) : NativeCVYLines.Profile :=
  let n := p.1
  let d := kernelM n + kernelM n + if p.2 then 1 else 0
  ((budget n,fieldWidth (kernelTarget n),d),(kernelFieldSetup n).2.1.getD [])

attribute [local irreducible] kernelFieldSetup kernelTarget fieldWidth budget kernelM

theorem profile_polytime :
    ComputableInPolyTime profile (encPair encUnary encBool) NativeCVYLines.encProfile := by
  have hn := fst encUnary encBool
  have hm := kernelM_polytime.comp hn
  have hd := unary_add' (unary_add' hm hm) ((snd encUnary encBool).ite (const 1) (const 0))
  have hp := (budget_polytime.comp hn).prod
    ((fieldWidth_polytime.comp (kernelTarget_polytime.comp hn)).prod hd)
  have hM := (kernelFieldSetup_polytime.comp hn).snd'.fst'
  unfold profile
  exact hp.prod (hM.optionGetDWithInput (const []))

theorem profile_admits (p : ℕ × Bool) :
    2 ^ ((profile p).1.2.1 * (profile p).1.2.2) ≤ (profile p).1.1 := by
  apply admits
  change _ + (if p.2 then 1 else 0) ≤ _
  split <;> omega

theorem scalar_admits (p : ℕ × Bool) :
    2 ^ (profile p).1.2.1 ≤ (profile p).1.1 := by
  change 2 ^ fieldWidth (kernelTarget p.1) ≤ budget p.1
  simpa only [mul_one] using admits p.1 1 (by omega)

theorem ambient_polytime :
    ComputableInPolyTime (NativeCVYLines.ambient ∘ profile) (encPair encUnary encBool)
      NativeCVYLines.encPointList :=
  NativeCVYLines.payload_polytime.snd'.comp profile_polytime

theorem lines_polytime :
    ComputableInPolyTime (NativeCVYLines.ordinaryLines ∘ profile) (encPair encUnary encBool)
      (encList NativeCVYLines.pairEncoding) := by
  -- The pair list uses binary radix labels rather than coordinate vectors.
  have h := NativeCVYLines.ordinaryLines_polytime.comp profile_polytime
  exact h

open Papers.LowTotalDegree.Tuple

theorem profile_exact (p : ℕ × Bool) (S : Selected p.1) :
    profile p = ((budget p.1,fieldWidth (kernelTarget p.1),
      kernelM p.1 + kernelM p.1 + if p.2 then 1 else 0),residueBoolWord S.modulus) := by
  simp only [profile,S.emitted,Option.getD_some]

theorem profile_admits_native (p : ℕ × Bool) :
    2 ^ ((profile p).1.2.1 * (profile p).1.2.2) ≤ nativeLayoutFieldBudget (profile p).1.1 :=
  (profile_admits p).trans (by unfold nativeLayoutFieldBudget; omega)

theorem scalar_admits_native (p : ℕ × Bool) :
    2 ^ (profile p).1.2.1 ≤ nativeLayoutFieldBudget (profile p).1.1 :=
  (scalar_admits p).trans (by unfold nativeLayoutFieldBudget; omega)

end HaltingLCS.NativeKernelResources

#print axioms HaltingLCS.NativeKernelResources.budget_polytime
#print axioms HaltingLCS.NativeKernelResources.admits
#print axioms HaltingLCS.NativeKernelResources.profile_polytime
#print axioms HaltingLCS.NativeKernelResources.profile_admits
#print axioms HaltingLCS.NativeKernelResources.profile_exact
#print axioms HaltingLCS.NativeKernelResources.profile_admits_native
