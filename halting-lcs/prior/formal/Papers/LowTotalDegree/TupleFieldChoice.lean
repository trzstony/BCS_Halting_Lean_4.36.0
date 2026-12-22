module

public import Papers.LowTotalDegree.TupleAnswerVerifier
public import Papers.LowTotalDegree.FriedlSudanAbsolute
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-! The characteristic-two field can be taken of size linear in the number of
wire coordinates, satisfying both the absolute classical line-decoding bound
and the half-root detection condition. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset EndToEnd

/-- Explicit (c_0=3200), supplied by the checked Friedl–Sudan bound. -/
def fieldTarget (h s : ℕ) : ℕ := max (3200 * (4 * h + 1)) (2 * (3 * s + 3 + 5 * (4 * h)))

def fieldExponent (h s : ℕ) : ℕ := Nat.clog 2 (fieldTarget h s)

abbrev verifierField (h s : ℕ) := GaloisField 2 (fieldExponent h s)

theorem fieldExponent_pos (h s : ℕ) : 0 < fieldExponent h s := by
  apply Nat.clog_pos (by decide : 1 < 2)
  exact lt_of_lt_of_le (by omega) (le_max_left ..)

theorem fieldTarget_le (h s : ℕ) : fieldTarget h s ≤ 2 ^ fieldExponent h s :=
  Nat.le_pow_clog (by decide : 1 < 2) _

theorem fieldPower_lt_twice (h s : ℕ) : 2 ^ fieldExponent h s < 2 * fieldTarget h s := by
  have hp := fieldExponent_pos h s
  have hT : 1 < fieldTarget h s := lt_of_lt_of_le (by omega) (le_max_left ..)
  have hpow := Nat.pow_pred_clog_lt_self 2 hT
  change 2 ^ (fieldExponent h s).pred < fieldTarget h s at hpow
  calc
    _ = 2 ^ ((fieldExponent h s).pred + 1) :=
      congrArg (fun n : ℕ => 2 ^ n) (Nat.succ_pred_eq_of_pos hp).symm
    _ = 2 * 2 ^ (fieldExponent h s).pred := by rw [pow_succ, Nat.mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left hpow (by decide)

theorem fieldPower_linear {h s : ℕ} (hs : s ≤ h) :
    2 ^ fieldExponent h s < 25600 * (h + 1) := by
  refine (fieldPower_lt_twice h s).trans_le ?_
  unfold fieldTarget
  omega

theorem verifierField_card (h s : ℕ) :
    Nat.card (verifierField h s) = 2 ^ fieldExponent h s :=
  GaloisField.card 2 _ (Nat.ne_of_gt (fieldExponent_pos h s))

theorem verifierField_bounds (h s : ℕ) [Fintype (verifierField h s)] :
    3200 * (4 * h + 1) ≤ Fintype.card (verifierField h s) ∧
      2 * (3 * s + 3 + 5 * (4 * h)) ≤ Fintype.card (verifierField h s) := by
  rw [← Nat.card_eq_fintype_card, verifierField_card]
  exact ⟨(le_max_left ..).trans (fieldTarget_le h s), (le_max_right ..).trans (fieldTarget_le h s)⟩

/-- The unconditional scalar decoding constant needed by the actual field choice. -/
theorem verifierField_classical (h s : ℕ) (hh : 1 ≤ h)
    [Fintype (verifierField h s)] [DecidableEq (verifierField h s)] :
    EndToEnd.Classical (code (verifierField h s) h (4 * h)) lineLaw 100 :=
  affine_line_classical_absolute hh (verifierField_bounds h s).1

end Papers.LowTotalDegree.Tuple
