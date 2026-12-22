module

public import Papers.LowTotalDegree.BCSHalting.RecoveryLineExtension
public import Papers.LowTotalDegree.BCSHalting.RecoveryNonzeroTrace
import Mathlib.Tactic

/-! Conditioning the punctured line word on a point entry costs at most
two, with the independent uniform nonzero trace and uniform line parameter. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryLineConditioning

open Finset Matrix LocalVerifierSampler RecoveryMaskMarginals
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The (r,w) address of point z at nonzero trace r. -/
def pointIndex (r : ThreeVariableVerifierCore.TraceIndex F) (z : F) : Index F :=
  ⟨(r.val, r.val * z), fun h => r.property (congrArg Prod.fst h)⟩

/-- A bijection between uniform trace/parameter and the point-entry slice. -/
def pointIndexEquiv :
    ThreeVariableVerifierCore.TraceIndex F × F ≃ {i : Index F // i.val.1 ≠ 0} where
  toFun a := ⟨pointIndex a.1 a.2, a.1.property⟩
  invFun i := (⟨i.val.val.1, i.property⟩, i.val.val.2 / i.val.val.1)
  left_inv p := by
    refine Prod.ext rfl ?_
    exact mul_div_cancel_left₀ p.2 p.1.property
  right_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    dsimp only [pointIndex]
    rw [mul_comm, div_mul_cancel₀ _ i.property]

theorem address_pointIndex {n : ℕ} (l : Line F n)
    (r : ThreeVariableVerifierCore.TraceIndex F) (z : F) :
    address l (pointIndex r z) = .inl (point l z, r) := by
  simp only [address, pointIndex, dite_eq_right r.property, mul_div_cancel_left₀ z r.property]

theorem card_traceIndex :
    Fintype.card (ThreeVariableVerifierCore.TraceIndex F) = Fintype.card F - 1 := by
  have h := Fintype.card_subtype_compl (fun r : F => r = 0)
  simpa only [Fintype.card_subtype_eq] using h

theorem point_index_card_bound :
    Fintype.card (Index F) ≤ 2 * Fintype.card (ThreeVariableVerifierCore.TraceIndex F × F) := by
  have h := Fintype.card_le_of_injective (α := Index F) Subtype.val Subtype.val_injective
  have hq := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F)
  have hc : Fintype.card F ≤ 2 * (Fintype.card F - 1) := by omega
  rw [Fintype.card_prod, card_traceIndex]
  exact h.trans (by rw [Fintype.card_prod, ← mul_assoc]; exact Nat.mul_le_mul_right _ hc)

/-- Restricting any nonnegative punctured-word loss to the point entries,
then writing it as an independent trace/parameter average, costs at most two. -/
theorem condition_nonzero (f : Index F → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (𝔼 r : ThreeVariableVerifierCore.TraceIndex F, 𝔼 z : F, f (pointIndex r z)) ≤
      2 * (𝔼 i : Index F, f i) := by
  let : Nonempty (ThreeVariableVerifierCore.TraceIndex F) := ⟨⟨1, one_ne_zero⟩⟩
  let : Nonempty (Index F) := ⟨pointIndex ⟨1, one_ne_zero⟩ 0⟩
  have hsum : (∑ p : ThreeVariableVerifierCore.TraceIndex F × F, f (pointIndex p.1 p.2)) ≤
      ∑ i, f i := by
    have he := Fintype.sum_equiv (pointIndexEquiv (F := F))
      (fun p => f (pointIndex p.1 p.2)) (fun i => f i.val) fun _ => rfl
    have hfilt : ∑ i ∈ univ.filter (fun i : Index F => i.val.1 ≠ 0), f i =
        ∑ i : {i : Index F // i.val.1 ≠ 0}, f i.val := by
      exact sum_subtype _ (fun i => by simp only [mem_filter, mem_univ, true_and]) _
    rw [he, ← hfilt]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hf i
  rw [← expect_product (fun p : ThreeVariableVerifierCore.TraceIndex F × F =>
    f (pointIndex p.1 p.2)), expect_eq_inv_sum, expect_eq_inv_sum]
  let q : ℝ := Fintype.card (ThreeVariableVerifierCore.TraceIndex F × F)
  let s : ℝ := Fintype.card (Index F)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < s := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : s ≤ 2 * q := by
    dsimp only [s, q]
    exact_mod_cast (point_index_card_bound (F := F))
  have hinv : q⁻¹ ≤ 2 * s⁻¹ := by
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm q⁻¹ s, ← div_eq_mul_inv]
    exact (div_le_iff₀ hq).mpr hcard
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hinv (sum_nonneg fun i _ => hf i))

end Papers.LowTotalDegree.BCSHalting.RecoveryLineConditioning
