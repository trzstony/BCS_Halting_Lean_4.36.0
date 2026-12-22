module

public import Papers.LowTotalDegree.TupleSampling
import Mathlib.Tactic

/-! Canonical visible representative and hidden point parameter in the manuscript's
line question. The representative is linear in the point at fixed direction. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset EndToEnd DiagonalSampling

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

local notation "Pt" => (Fin m → F)

omit [Fintype F] in
theorem pivots_nonempty (v : Pt) (hv : v ≠ 0) :
    (univ.filter fun j => v j ≠ 0).Nonempty := by
  by_contra h
  apply hv
  funext j
  change v j = 0
  by_contra hne
  exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hne⟩⟩

omit [Fintype F] in
/-- The smallest coordinate in which a nonzero direction is nonzero. -/
def firstPivot (v : Pt) (hv : v ≠ 0) : Fin m :=
  (univ.filter fun j => v j ≠ 0).min' (pivots_nonempty v hv)

omit [Fintype F] in
theorem firstPivot_nonzero (v : Pt) (hv : v ≠ 0) : v (firstPivot v hv) ≠ 0 := by
  have h : firstPivot v hv ∈ univ.filter (fun j => v j ≠ 0) :=
    min'_mem _ (pivots_nonempty v hv)
  exact (mem_filter.mp h).2

omit [Fintype F] [DecidableEq F] in
/-- Sending the canonical representative is a linear operation at fixed direction. -/
def representativeLinear (v : Pt) (j : Fin m) : Pt →ₗ[F] Pt where
  toFun x := x - ((x j / v j) • v)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_div]
    ring
  map_smul' c x := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc]
    ring

omit [Fintype F] [DecidableEq F] in
@[simp] theorem representativeLinear_apply (v : Pt) (j : Fin m) (x : Pt) :
    representativeLinear v j x = x - ((x j / v j) • v) := rfl

omit [Fintype F] [DecidableEq F] in
theorem representative_zero_pivot {v : Pt} {j : Fin m} (hj : v j ≠ 0) (x : Pt) :
    representativeLinear v j x j = 0 := by
  simp [div_mul_cancel₀ _ hj]

omit [Fintype F] [DecidableEq F] in
theorem representative_eq_along {v : Pt} {j : Fin m} (hj : v j ≠ 0)
    (x : Pt) (a : F) :
    representativeLinear v j (x + a • v) = representativeLinear v j x := by
  rw [map_add, map_smul]
  have h : representativeLinear v j v = 0 := by simp [hj]
  simp [h]

theorem representative_eq_of_mem {v x y : Pt} {j : Fin m} (hj : v j ≠ 0) (hy : y ∈ line x v) :
    representativeLinear v j y = representativeLinear v j x := by
  obtain ⟨a, rfl⟩ := mem_line.mp hy
  exact representative_eq_along hj x a

omit [Fintype F] [DecidableEq F] in
/-- The verifier uses this equality to check a line polynomial without including its
evaluation point in Alice's question. -/
theorem point_from_representative (v : Pt) (j : Fin m) (x : Pt) :
    representativeLinear v j x + (x j / v j) • v = x := by simp

theorem representative_in_line (v x : Pt) (j : Fin m) :
    representativeLinear v j x ∈ line x v :=
  mem_line.mpr ⟨-(x j / v j), by simp [sub_eq_add_neg]⟩

omit [Fintype F] [DecidableEq F] in
theorem representative_ker {v : Pt} {j : Fin m} (hj : v j ≠ 0) (x : Pt) :
    representativeLinear v j x = 0 ↔ ∃ t : F, x = t • v := by
  constructor
  · intro h
    exact ⟨x j / v j, sub_eq_zero.mp h⟩
  · rintro ⟨t, rfl⟩
    rw [map_smul]
    simp [hj]

end Papers.LowTotalDegree.Tuple
