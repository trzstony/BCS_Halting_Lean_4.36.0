import NativeCVYLines

/-! Ordinal lookup in the native ordinary affine-line table. -/

set_option autoImplicit false

namespace HaltingLCS.NativeCVYLines

open Papers.LowTotalDegree Papers.LowTotalDegree.Tuple
open Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler
open ProjectionPCPFieldBitNativeCodec

/-- The ordinal assigned by the exact line equivalence retrieves the two
canonical point labels from the actual native enumeration. -/
theorem ordinaryLineLookup {k d : ℕ} (M : Vector (ZMod 2) (k + 1))
    (hm : (Modulus M).Monic) (hd : (Modulus M).natDegree = k) (budget : ℕ)
    [Fact (Irreducible (Modulus M))] [Fintype (AdjoinRoot (Modulus M))]
    [DecidableEq (AdjoinRoot (Modulus M))]
    (hLead : M.get (Fin.last k) = 1)
    (hbS : 2 ^ k ≤ nativeLayoutFieldBudget budget)
    (hbA : 2 ^ (k * d) ≤ nativeLayoutFieldBudget budget)
    (l : Line (AdjoinRoot (Modulus M)) d) :
    (ordinaryLines ((budget, k, d), residueBoolWord M)).getD
        ((ordinaryLineEquiv M hm hd budget hLead hbS hbA).symm l).val (0, 0) =
      canonicalPair M hm hd l := by
  unfold ordinaryLineEquiv
  simp only [Equiv.symm_symm, Equiv.symm_trans_apply]
  rw [List.getD_eq_getElem _ _ (Fin.isLt _)]
  exact congrArg Subtype.val
    ((List.Nodup.getEquiv _ (ordinaryLines_nodup _)).apply_symm_apply _)

end HaltingLCS.NativeCVYLines

#print axioms HaltingLCS.NativeCVYLines.ordinaryLineLookup
