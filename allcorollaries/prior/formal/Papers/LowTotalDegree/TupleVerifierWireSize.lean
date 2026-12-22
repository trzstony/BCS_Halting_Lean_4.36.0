module

public import Papers.LowTotalDegree.TupleFieldChoice
public import Papers.LowTotalDegree.TupleVerifierArithmetic
import Mathlib.Tactic

/-! Exact wire alphabet bounds and the resulting field-operation count for
the factored verifier. The binary runtime of implementing field arithmetic is
a separate claim from these machine-independent counts. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

/-- Each field symbol needs exactly the exponent many bits in a complete
binary coding, and this exponent is logarithmic in the wire count. -/
theorem fieldExponent_clog_add {h s : ℕ} (hs : s ≤ h) :
    fieldExponent h s ≤ 15 + Nat.clog 2 (h + 1) := by
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) (h + 1)
  have h := (fieldPower_linear hs).trans_le
    (show 25600 * (h + 1) ≤ 2 ^ 15 * 2 ^ Nat.clog 2 (h + 1) from
      (Nat.mul_le_mul_right (h + 1) (by decide : 25600 ≤ 2 ^ 15)).trans
        (Nat.mul_le_mul_left (2 ^ 15) hpow))
  rw [← pow_add] at h
  exact (Nat.pow_lt_pow_iff_right (by decide : (1 : ℕ) < 2)).mp h |>.le

/-- At most this many field elements occur in either answer, before the
choice of the concrete binary encoding. -/
def answerWireSymbols (h : ℕ) : ℕ := (h + 5) * (4 * h + 1)

theorem answerWireSymbols_quadratic (h : ℕ) : answerWireSymbols h ≤ 20 * (h + 1) ^ 2 := by
  unfold answerWireSymbols
  nlinarith

/-- A uniform bound in field operations, including the hidden line parameter,
all line-component Horner checks, and the always-checked identity. The maximum
does not charge question generation by the source verifier. -/
def verifierFieldOps (h s : ℕ) : ℕ := 1 + 2 * answerWireSymbols h + (65 * s + 4 * h + 12)

theorem verifierFieldOps_quadratic {h s : ℕ} (hs : s ≤ h) :
    verifierFieldOps h s ≤ 109 * (h + 1) ^ 2 := by
  have hw := answerWireSymbols_quadratic h
  unfold verifierFieldOps
  nlinarith

end Papers.LowTotalDegree.Tuple
