import ActualCornerErrorsLeakage

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.ActualCornerErrors
open Matrix
open Papers.LowTotalDegree.BCSHalting BaseRestrictionGap HaltingLCSCornerBoundary

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
variable {G : Type} [Group G]
local notation "M" => Matrix n n ℂ

theorem corner_distance_triangle (e : M) (he : e ≠ 0) (A B C : U n) :
    atCorner e ((A : M) - C) ‖e‖ ≤
      atCorner e ((A : M) - B) ‖e‖ + atCorner e ((B : M) - C) ‖e‖ := by
  rw [show ((A : M) - C) = ((A : M) - B) + ((B : M) - C) by abel]
  exact atCorner_add_le e _ _ (norm_pos_iff.mpr he)

theorem corner_distance_symm (e : M) (A B : U n) :
    atCorner e ((A : M) - B) ‖e‖ = atCorner e ((B : M) - A) ‖e‖ := by
  rw [← atCorner_neg e ((A : M) - B) ‖e‖, neg_sub]

/-- Positive elementary words suffice; this telescope changes only
the left multiplier of the next difference. It needs no prior
boundary bound for the table symbols on the right. -/
theorem table_product_column_error (e : M) (he : e ≠ 0) (B : G → U n)
    (ε η : ℝ) (_hε : 0 ≤ ε)
    (hm : ∀ g h, atCorner e ((B (g*h) : M) - ((B g * B h : U n) : M)) ‖e‖ ≤ ε)
    (h₁ : atCorner e ((B 1 : M) - 1) ‖e‖ ≤ η)
    (w : List G) :
    atCorner e ((B w.prod : M) - (((w.map B).prod : U n) : M)) ‖e‖ ≤
      (w.length : ℝ) * ε + η := by
  induction w with
  | nil => simpa only [List.prod_nil, List.map_nil, List.length_nil, Nat.cast_zero, zero_mul, zero_add, OneMemClass.coe_one] using h₁
  | cons g w ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hT := corner_distance_triangle e he (B (g*w.prod)) (B g * B w.prod) (B g * (w.map B).prod)
    have hL : atCorner e (((B g * B w.prod : U n) : M) - ((B g * (w.map B).prod : U n) : M)) ‖e‖ =
        atCorner e ((B w.prod : M) - ((w.map B).prod : M)) ‖e‖ := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mul_sub, atCorner_left_unitary]
    rw [hL] at hT
    linarith only [hT, hm g w.prod, ih]

omit [Group G] in
theorem boundary_product_of_list (e : M) (he : e ≠ 0) (B : G → U n)
    (β : ℝ) (_hβ : 0 ≤ β) (w : List G)
    (hw : ∀ s ∈ w, boundary e ‖e‖ (B s) ≤ β) :
    boundary e ‖e‖ ((w.map B).prod) ≤ (w.length : ℝ) * β := by
  induction w with
  | nil => simp [boundary]
  | cons g w ih =>
    have h1 := boundary_mul e (norm_pos_iff.mpr he) (B g) ((w.map B).prod)
    have h2 := hw g List.mem_cons_self
    have h3 := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h1,h2,h3]

/-- From one finite elementary name for a table entry, obtain a
corner-relative budget independent of the dimension and block rank. -/
theorem binary_entry_boundary (e : M) (he : e ≠ 0) (hE : e.IsHermitian) (hee : e*e = e)
    (B : G → U n) (ε η β : ℝ) (hε : 0 ≤ ε) (_hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hm : ∀ g h, atCorner e ((B (g*h) : M) - ((B g * B h : U n) : M)) ‖e‖ ≤ ε)
    (h₁ : atCorner e ((B 1 : M) - 1) ‖e‖ ≤ η)
    (w : List G) (hw : ∀ s ∈ w, boundary e ‖e‖ (B s) ≤ β) :
    boundary e ‖e‖ (B w.prod) ^ 2 ≤
      2 * ((w.length : ℝ) * β) ^ 2 + 4 * ((w.length : ℝ) * ε + η) ^ 2 := by
  have hA := table_product_column_error e he B ε η hε hm h₁ w
  have hB := boundary_product_of_list e he B β hβ w hw
  have h := boundary_squared_perturbation e he hE hee ((w.map B).prod) (B w.prod)
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · exact pow_le_pow_left₀ (boundary_nonneg e (norm_nonneg _) _) hB 2
  · exact pow_le_pow_left₀ (by unfold atCorner; positivity) hA 2

end
end HaltingLCS.ActualCornerErrors

#print axioms HaltingLCS.ActualCornerErrors.binary_entry_boundary
