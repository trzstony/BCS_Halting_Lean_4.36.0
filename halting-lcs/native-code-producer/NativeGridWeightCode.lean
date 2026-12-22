import NativeGridProgram

namespace HaltingLCS.NativeGridFeasibility

open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes

@[simp] theorem canon_zeroCode : ofRat (ratValue zeroCode) = zeroCode := by
  rw [ratValue_zero]
  rfl

@[simp] theorem canon_yield_one (q : ℕ) :
    ofRat (ratValue (1,0,q)) = (1,0,q) := by
  have hq : q + 1 ≠ 0 := Nat.succ_ne_zero _
  have hnorm : Rat.normalize 1 (q+1) hq =
      ⟨1,q+1,hq,by simp⟩ := by
    apply Rat.normalize_eq_mk'
  have hv : ratValue (1,0,q) = Rat.normalize 1 (q+1) hq := by
    change ((1 : ℚ) - 0) / ((q+1 : ℕ) : ℚ) = _
    rw [sub_zero, show (1 : ℚ) = ((1 : ℕ) : ℚ) from rfl,
      Rat.natCast_div_eq_divInt, Rat.divInt_ofNat, Rat.normalize_eq_mkRat]
    rfl
  rw [hv,hnorm]
  simp [ofRat]

end HaltingLCS.NativeGridFeasibility
