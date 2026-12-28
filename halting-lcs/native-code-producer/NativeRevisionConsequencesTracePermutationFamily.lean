import NativeRevisionConsequencesTracePermutationLift

/-! The two-sheet lift preserves the exact involution, centrality,
within-row commutation and signed triple laws of numeric literal solutions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTracePermutationFamily
open Classical Matrix
open NativeRevisionConsequencesTraceSignedPermutation
open NativeRevisionConsequencesTracePermutationLift
noncomputable section
variable {N : Type} [Fintype N]

theorem lift_commute (a b : SignedData N) (h : Commute a.matrix b.matrix) :
    Commute a.lift b.lift := by
  change a.lift * b.lift = b.lift * a.lift
  rw [← lift_mul,← lift_mul]
  congr 1
  apply matrix_injective
  simpa only [matrix_mul] using h.eq

theorem lift_square (a : SignedData N) (h : a.matrix * a.matrix = 1) :
    a.lift * a.lift = 1 := by
  rw [← lift_mul,← lift_one]
  congr 1
  apply matrix_injective
  rwa [matrix_mul,matrix_one]

theorem lift_central (a : SignedData N) :
    Commute a.lift (SignedData.minusOne N).lift := by
  apply lift_commute
  rw [matrix_minusOne]
  change a.matrix * -(1 : Matrix N N ℂ) = -1 * a.matrix
  simp

theorem signed_family_lift {V I : Type} (A : V → Matrix N N ℂ)
    (hA : ∀ v, SignedPermutation (A v)) (hSquare : ∀ v, A v * A v = 1)
    (row : I → Fin 3 → V) (rhs : I → Bool)
    (hComm : ∀ i s t, Commute (A (row i s)) (A (row i t)))
    (hProd : ∀ i, A (row i 0) * A (row i 1) * A (row i 2) =
      if rhs i then -(1 : Matrix N N ℂ) else 1) :
    ∃ (P : V → Equiv.Perm (N × Bool)) (J : Equiv.Perm (N × Bool)),
      J * J = 1 ∧ (∀ x, J x ≠ x) ∧
      (∀ v, P v * P v = 1) ∧ (∀ v, Commute (P v) J) ∧
      (∀ i s t, Commute (P (row i s)) (P (row i t))) ∧
      ∀ i, P (row i 0) * P (row i 1) * P (row i 2) = if rhs i then J else 1 := by
  let D (v : V) := chooseData (hA v)
  have hD (v : V) : (D v).matrix = A v := chooseData_matrix (hA v)
  refine ⟨fun v => (D v).lift,(SignedData.minusOne N).lift,
    lift_minusOne_involution,lift_minusOne_fixedPointFree,?_,?_,?_,?_⟩
  · intro v
    apply lift_square
    simpa only [hD] using hSquare v
  · intro v
    exact lift_central _
  · intro i s t
    apply lift_commute
    simpa only [hD] using hComm i s t
  · intro i
    apply lift_row
    simpa only [hD] using hProd i
end
end HaltingLCS.NativeRevisionConsequencesTracePermutationFamily
#print axioms HaltingLCS.NativeRevisionConsequencesTracePermutationFamily.signed_family_lift
