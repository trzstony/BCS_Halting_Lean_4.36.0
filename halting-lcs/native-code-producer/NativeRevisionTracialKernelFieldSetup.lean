import NativeKernelParameters
import NativeRevisionTracialField
import Mathlib.Tactic

/-! Minimal executable characteristic-two field selection for the revised kernel.
No dense grid or raw proof-table construction is needed for these lemmas. -/
open Papers.LowTotalDegree Polynomial Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeFieldMasks

namespace HaltingLCS.NativeRevisionTracialFieldSetup.Kernel

def target (n : ℕ) : ℕ := kernelLocations n * (2*kernelDegree n + 1)

theorem target_polytime : ComputableInPolyTime target encUnary encUnary :=
  unary_mul' kernelLocations_polytime
    (unary_add' (unary_mul' (const 2) kernelDegree_polytime) (const 1))

def setup (n : ℕ) := fieldSetup (target n)

theorem setup_polytime : ComputableInPolyTime setup encUnary fieldSetupEncoding :=
  fieldSetup_polytime.comp target_polytime

theorem target_ge_two (n : ℕ) : 2 ≤ target n := by
  have hh : 4 ≤ kernelLocations n := by unfold kernelLocations; omega
  exact (by omega : 2 ≤ kernelLocations n).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*kernelDegree n+1))

theorem width_exact (n : ℕ) : fieldWidth (target n) = Nat.clog 2 (target n) := by
  unfold fieldWidth
  rw [max_eq_right (target_ge_two n)]

theorem order_ge (n : ℕ) : target n ≤ fieldOrder (target n) :=
  (le_max_right ..).trans (target_le_order _)

theorem order_lt (n : ℕ) : fieldOrder (target n) < 2*target n := by
  simpa only [max_eq_right (target_ge_two n)] using order_lt_double (target n)

private theorem local_kernelH_ge (N : ℕ) : 4 ≤ kernelH N := by
  apply Nat.succ_le_of_lt
  change 3 < Nat.clog 2 (kernelN N)
  exact (Nat.lt_clog_iff_pow_lt (by decide)).2
    (by have h : 16 ≤ kernelN N := le_max_left _ _; norm_num; omega)

theorem field_condition (n : ℕ) :
    max (1+2*kernelM n) (2*kernelDegree n+1) ≤ fieldOrder (target n) ∧
      (kernelDegree n+1)^2 ≤ 2*fieldOrder (target n) := by
  apply NativeRevisionTracialField.kernel_field (L := kernelLocations n)
  · unfold kernelDegree
    omega
  · unfold kernelLocations
    have hh : 4 ≤ kernelH n := local_kernelH_ge n
    have h : kernelM n * 2 ≤ kernelM n * (kernelH n+1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · unfold kernelDegree kernelLocations
    have h : 3 * kernelM n * (kernelH n-1) ≤ 3*kernelM n*kernelH n :=
      Nat.mul_le_mul_left _ (Nat.sub_le ..)
    nlinarith
  · exact order_ge n

theorem selected (n : ℕ) :
    ∃ v : Vector (ZMod 2) (fieldWidth (target n)+1),
      (setup n).2.1 = some (Tuple.residueBoolWord v) ∧
      (Tuple.polynomialFromWire v.get).Monic ∧
      Irreducible (Tuple.polynomialFromWire v.get) ∧
      (Tuple.polynomialFromWire v.get).natDegree = fieldWidth (target n) :=
  fieldSetup_correct (target n)

end HaltingLCS.NativeRevisionTracialFieldSetup.Kernel

#print axioms HaltingLCS.NativeRevisionTracialFieldSetup.Kernel.selected
#print axioms HaltingLCS.NativeRevisionTracialFieldSetup.Kernel.setup_polytime
#print axioms HaltingLCS.NativeRevisionTracialFieldSetup.Kernel.field_condition
