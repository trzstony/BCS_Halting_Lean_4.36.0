import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The revised field requirements are reached by the two smaller choices
of field order, independently of the concrete finite-field representation. -/
namespace HaltingLCS.NativeRevisionTracialField

theorem cvy_field (m s b q : ℕ) (hm : m ≤ b) (hs : s ≤ b)
    (hq : (b+1)^2 ≤ q) :
    (max s (2*s+1) ≤ q ∧ (s+1)^2 ≤ 2*q) ∧
      (max m (2*b+1) ≤ q ∧ (b+1)^2 ≤ 2*q) := by
  have h2 : 2*b+1 ≤ (b+1)^2 := by nlinarith
  have hsb : (s+1)^2 ≤ (b+1)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

theorem kernel_field (m d L q : ℕ) (hd : 1 ≤ d)
    (hm : 1+2*m ≤ L) (hL : d+1 ≤ 3*L) (hq : L*(2*d+1) ≤ q) :
    max (1+2*m) (2*d+1) ≤ q ∧ (d+1)^2 ≤ 2*q := by
  have hLpos : 1 ≤ L := by omega
  have hq₁ : 1+2*m ≤ q :=
    hm.trans ((Nat.le_mul_of_pos_right L (by omega : 0 < 2*d+1)).trans hq)
  have hq₂ : 2*d+1 ≤ q :=
    ((Nat.le_mul_of_pos_left (2*d+1) (by omega : 0 < L))).trans hq
  have h3 : 3*(d+1) ≤ 2*(2*d+1) := by omega
  have hstep : (d+1)*(d+1) ≤ (3*L)*(d+1) := Nat.mul_le_mul_right _ hL
  have hstep' : (3*L)*(d+1) ≤ L*(2*(2*d+1)) := by
    calc
      _ = L*(3*(d+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  refine ⟨max_le hq₁ hq₂, ?_⟩
  rw [pow_two]
  exact hstep.trans (hstep'.trans (by rw [show L*(2*(2*d+1)) = 2*(L*(2*d+1)) by ring]; exact Nat.mul_le_mul_left 2 hq))

end HaltingLCS.NativeRevisionTracialField
#print axioms HaltingLCS.NativeRevisionTracialField.cvy_field
#print axioms HaltingLCS.NativeRevisionTracialField.kernel_field
