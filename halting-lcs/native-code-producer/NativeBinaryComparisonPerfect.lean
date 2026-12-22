import NativeBinaryComparisonUnpadded

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeBinaryComparison
noncomputable section
open Papers.LowTotalDegree.BCSHalting
open Matrix AffineGameReuse HaltingLCSBinaryComparison ProjectiveLegalRows
open ConcreteVerifierPerfect

variable {X Y : Type} [Fintype X] [Fintype Y] {k b m : ℕ}

theorem padded_shift (D : Data X Y k) (_hb : ∀ x, D.width x ≤ b) (x : X) (y : Y)
    (h : Bits (D.width x)) (s : Bits k) :
    padBits (b := b) (h + (D.linear x y).transpose.mulVec s) =
      padBits h + (paddedLinear (F := F₂) D x y).transpose.mulVec s := by
  funext i
  by_cases hi : i.val < D.width x
  · simp [padBits, paddedLinear, hi, Matrix.mulVec, dotProduct]
  · simp [padBits, paddedLinear, hi, Matrix.mulVec, dotProduct]

theorem extendKey_name (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) (r : URow D) (i : Fin 3) :
    extendKey (b := b) D (uname D r i) =
      ComparisonRowSampling.name (paddedLinear D) (extendRow D r) i := by
  fin_cases i
  · rfl
  · change Sum.inr (Sum.inl (r.1, _)) = Sum.inr (Sum.inl (r.1, _))
    rw [padded_shift D hb]
  · rfl

theorem extend_rhs (D : Data X Y k) (r : URow D) :
    ComparisonFiberGame.rhs D (1 : F₂) (extendRow (b := b) D r) = urhs D r :=
  rhs_eq_binary_dot D _

structure Reflections (D : Data X Y k) (m : ℕ) where
  op : UKey D → Matrix (Fin m) (Fin m) ℂ
  hermitian : ∀ v, (op v).IsHermitian
  square : ∀ v, op v * op v = 1
  commute_row : ∀ r : URow D, 0 < rowMass D r →
    ∀ i j, Commute (op (uname D r i)) (op (uname D r j))
  parity : ∀ r : URow D, 0 < rowMass D r →
    op (uname D r 0) * op (uname D r 1) * op (uname D r 2) =
      (signBit (urhs D r) : ℂ) • 1

def unpadded_reflections (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) (P : AffineProjectors D m) :
    Reflections D m where
  op v := reflectionFamily (b := b) P (extendKey D v)
  hermitian v := reflectionFamily_hermitian P (extendKey D v)
  square v := reflectionFamily_square P (extendKey D v)
  commute_row r hr i j := by
    have hw : 0 < D.weight r.1 r.2.1 := by
      by_contra! h
      exact (not_le_of_gt hr) (div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h (by positivity)) (by positivity))
    simpa only [extendKey_name D hb] using (row_operator_solution hb P (extendRow D r) hw).1 i j
  parity r hr := by
    have hw : 0 < D.weight r.1 r.2.1 := by
      by_contra! h
      exact (not_le_of_gt hr) (div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h (by positivity)) (by positivity))
    simpa only [extendKey_name D hb, ← extend_rhs (b := b) D r] using
      (row_operator_solution hb P (extendRow D r) hw).2

end
end HaltingLCS.NativeBinaryComparison

#print axioms HaltingLCS.NativeBinaryComparison.unpadded_reflections
