import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualCornerErrorsChain
import ActualTableBoundary

set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Matrix Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCSRootWords HaltingLCSExtendTable
open HaltingGroupWitness (value)
open SlofstraSixRows HaltingLCSCornerBoundary UniformWordProjections

noncomputable section
variable {n Y : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable (T : Spec) (r : ℕ) (hr : 4 < r)

def tableSides (U : Names T r hr → unitary M) : TablePattern r → unitary M × unitary M
  | .inl (g,h) => (U (.binary g) * U (.binary h), U (.binary (g*h)))
  | .inr p => (U (.binary (elementaryTable r p)),
      U (.root (.inl p.val.1) (.inl p.val.2) (topAllowed p.property) 1))

def tableDifference (U : Names T r hr → unitary M) (p : TablePattern r) : M :=
  ((tableSides T r hr U p).1 : M) - (tableSides T r hr U p).2

theorem table_raw_norm_eq (U : Names T r hr → unitary M) (p : TablePattern r) :
    ‖rawDefect T r hr U ⟨.table,p⟩‖ = ‖tableDifference T r hr U p‖ := by
  let v := tableSides T r hr U p
  have he : value U (wordFor T r hr ⟨.table,p⟩) = v.1 * v.2⁻¹ := by
    rcases p with ⟨g,h⟩ | p
    · change value U (tableWord g h) = _
      simp [tableWord, value, HaltingConjugacyWords.eval, v, tableSides, mul_assoc]
    · change value U (idWord p.val.1 p.val.2 p.property) = _
      simp [idWord, value, HaltingConjugacyWords.eval, v, tableSides, elementaryTable]
  unfold rawDefect tableDifference
  rw [he, ← frobenius_mul_unitary v.2]
  change ‖(((v.1 : M) * (v.2⁻¹ : unitary M).val) - 1) * (v.2 : M)‖ =
    ‖(v.1 : M) - (v.2 : M)‖
  have hI : (v.2⁻¹ : unitary M).val * (v.2 : M) = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg Subtype.val (inv_mul_cancel v.2)
  rw [Matrix.sub_mul, one_mul, Matrix.mul_assoc, hI, Matrix.mul_one]

def tableCornerBudget (U : Names T r hr → unitary M) (q : M) : ℝ :=
  ∑ p : TablePattern r, atCorner q (tableDifference T r hr U p) ‖q‖ ^ 2

theorem tableCornerBudget_nonneg (U : Names T r hr → unitary M) (q : M) :
    0 ≤ tableCornerBudget T r hr U q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The table penalties are the true side differences on the original
columns. Their combined normalized budget is bounded before assuming
any of the binary table unitaries preserve the chosen corner. -/
theorem table_side_local_budget [Fintype Y] [Nonempty n] (q : Y → M) (hq : Partition q)
    (hn : ∀ i, q i ≠ 0) (U : Names T r hr → unitary M) :
    (∑ i, mass (q i) * tableCornerBudget T r hr U (q i)) ≤
      5 * (Fintype.card (TablePattern r) : ℝ) *
      literalMean T r hr (fun s => ‖rawDefect T r hr U s‖ ^ 2 / (Fintype.card n : ℝ)) := by
  have he : (∑ i, mass (q i) * tableCornerBudget T r hr U (q i)) =
      ∑ p : TablePattern r, ‖rawDefect T r hr U ⟨.table,p⟩‖ ^ 2 / (Fintype.card n : ℝ) := by
    unfold tableCornerBudget
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => by
      rw [projected_corner_mass q hq hn, table_raw_norm_eq]
  rw [he, ← Fintype.card_mul_expect]
  have h := family_le_mean r hr (relLaw T).Seed (firstLaw T).Seed
    ((firstLaw T).Seed × (firstLaw T).Seed)
    (fun f s => ‖rawDefect T r hr U ⟨f,s⟩‖ ^ 2 / (Fintype.card n : ℝ))
    (fun _ _ => by positivity) .table
  have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card (TablePattern r) : ℝ))
  exact hm.trans_eq (by unfold literalMean testMean; ring)

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.table_raw_norm_eq
#print axioms HaltingLCS.QuadraticSelected.table_side_local_budget
