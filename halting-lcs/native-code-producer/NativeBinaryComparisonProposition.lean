import NativeBinaryComparisonPerfect
import NativeBinaryComparisonTickets

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeBinaryComparison
noncomputable section
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition AffineGameReuse
open RationalVerifierCode ConcreteVerifierPerfect ProjectiveLegalRows SampledComparisonGame
open Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] {k b : ℕ}

def comparisonCode (D : Data X Y k) : Code (URow D) (UKey D) :=
  ⟨fun r => (uname D r,urhs D r), rowMass D,rowMass_nonneg D,rowMass_total D,row_distinct D⟩

theorem rational_le_unpadded (D : Data X Y k) :
    entangledValue (rationalOccurrence (comparisonCode D)) ≤ entangledValue (ugame D) := by
  apply IncidencePullback.value_le (ugame D) (rationalOccurrence (comparisonCode D))
    id id (umass D) Prod.snd (fun a => uname D a.2 a.1) rfl
  · funext x y
    classical
    change pushedWeight (fun i : Fin 3 × URow D => (slotMass (comparisonCode D) (i.2,i.1) : ℝ))
      Prod.snd (fun i => uname D i.2 i.1) x y =
      pushedWeight (umass D) Prod.snd (fun i => uname D i.2 i.1) x y
    unfold pushedWeight
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.2 = x ∧ uname D i.2 i.1 = y <;> simp [h, comparisonCode,slotMass,umass]
  · intro i a z
    change decide (parity3 a = urhs D i.2 ∧ responseAtSlot a (uslot (uname D i.2 i.1)) = z) =
      ThreeVariableVerifierCore.accept (uname D i.2,urhs D i.2) (uname D i.2 i.1) a z
    rw [uslot_name]
    exact (ThreeVariableVerifierCore.accept_slot_eq (uname D i.2,urhs D i.2)
      (row_distinct D i.2) i.1 a z).symm

/-- Exact variable-width binary rows, including zero masks. The ticket type
is precisely the uniform row occurrence list after rational duplication. -/
theorem binary_comparison_proposition (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) :
    (∀ r : URow D, Function.Injective ((comparisonCode D).row r).1) ∧
    (∀ m, AffineProjectors D m → ∃ U : UKey D → Matrix (Fin m) (Fin m) ℂ,
      (∀ v, (U v).IsHermitian ∧ U v * U v = 1) ∧
      ∀ t : Ticket (comparisonCode D),
        (∀ i j, Commute (U (uname D t.1 i)) (U (uname D t.1 j))) ∧
        U (uname D t.1 0) * U (uname D t.1 1) * U (uname D t.1 2) =
          (signBit (urhs D t.1) : ℂ) • 1) ∧
    (entangledValue (asGame D hb) ≤ 1 / 1000000 →
      entangledValue (ticketOccurrence (comparisonCode D)) ≤ 9135 / 10000) := by
  refine ⟨row_distinct D, ?_, ?_⟩
  · intro m P
    let R := unpadded_reflections D hb P
    refine ⟨R.op, fun v => ⟨R.hermitian v,R.square v⟩, fun t => ?_⟩
    have hp : 0 < rowMass D t.1 := by
      have ht : 0 < (multiplicity (comparisonCode D) t.1 : ℚ) := by
        exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) t.2.isLt)
      rw [multiplicity_cast] at ht
      exact pos_of_mul_pos_right ht (by positivity)
    exact ⟨R.commute_row t.1 hp,R.parity t.1 hp⟩
  · intro h
    exact (ticket_le _).trans ((rational_le_unpadded D).trans (unpadded_sound D hb h))

def maximalWidth (D : Data X Y k) : ℕ :=
  Finset.univ.sup D.width

theorem width_le_maximal (D : Data X Y k) (x : X) : D.width x ≤ maximalWidth D :=
  Finset.le_sup (f := D.width) (Finset.mem_univ x)

/-- No externally supplied bound on the Alice widths is required. The
input-value coordinates are padded to the maximum and spare coordinates are
ignored, while the produced comparison rows use the original widths. -/
theorem binary_comparison (D : Data X Y k) :
    (∀ r : URow D, Function.Injective ((comparisonCode D).row r).1) ∧
    (∀ m, AffineProjectors D m → ∃ U : UKey D → Matrix (Fin m) (Fin m) ℂ,
      (∀ v, (U v).IsHermitian ∧ U v * U v = 1) ∧
      ∀ t : Ticket (comparisonCode D),
        (∀ i j, Commute (U (uname D t.1 i)) (U (uname D t.1 j))) ∧
        U (uname D t.1 0) * U (uname D t.1 1) * U (uname D t.1 2) =
          (signBit (urhs D t.1) : ℂ) • 1) ∧
    (entangledValue (asGame D (width_le_maximal D)) ≤ 1 / 1000000 →
      entangledValue (ticketOccurrence (comparisonCode D)) ≤ 9135 / 10000) :=
  binary_comparison_proposition D (width_le_maximal D)

end
end HaltingLCS.NativeBinaryComparison
#print axioms HaltingLCS.NativeBinaryComparison.binary_comparison_proposition

#print axioms HaltingLCS.NativeBinaryComparison.binary_comparison
