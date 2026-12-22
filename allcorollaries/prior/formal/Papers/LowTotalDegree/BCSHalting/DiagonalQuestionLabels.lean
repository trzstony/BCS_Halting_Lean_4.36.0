module

public import Lean

/-! Question-record distinction for main.tex Appendix A.
The original MIP*=RE diagonal question carries the truncated direction.
An enlarged question format keeping the raw auxiliary entries is different.
When retaining only the full-direction branch (no coordinates discarded),
these direction labels agree exactly. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

universe u

/-- Discard the first `k` coordinates, retaining the original vector width.
In the original convention `k = j - 1` for the one-based selector `j`. -/
def truncateDirection {F : Type u} [Zero F] {m : Nat}
    (k : Nat) (v : Fin m → F) (i : Fin m) : F :=
  if i.val < k then 0 else v i

theorem discarded_direction_coordinate {F : Type u} [Zero F] {m k : Nat}
    (v : Fin m → F) (i : Fin m) (hi : i.val < k) :
    truncateDirection k v i = 0 := ite_eq_left hi

theorem retained_direction_coordinate {F : Type u} [Zero F] {m k : Nat}
    (v : Fin m → F) (i : Fin m) (hi : k ≤ i.val) :
    truncateDirection k v i = v i := ite_eq_right (Nat.not_lt.mpr hi)

theorem full_direction_labels_agree {F : Type u} [Zero F] {m : Nat}
    (v : Fin m → F) : truncateDirection 0 v = v := by
  funext i
  exact retained_direction_coordinate v i (Nat.zero_le _)

/-- When two raw directions agree on retained coordinates they have the same
original question label, even if their discarded entries differ. -/
theorem truncated_labels_agree_of_retained {F : Type u} [Zero F] {m k : Nat}
    {v w : Fin m → F} (h : ∀ i, k ≤ i.val → v i = w i) :
    truncateDirection k v = truncateDirection k w := by
  funext i
  by_cases hi : i.val < k
  · rw [discarded_direction_coordinate v i hi, discarded_direction_coordinate w i hi]
  · have hki := Nat.le_of_not_gt hi
    rw [retained_direction_coordinate v i hki, retained_direction_coordinate w i hki, h i hki]

theorem raw_and_truncated_labels_differ {F : Type u} [Zero F] {m k : Nat}
    (v : Fin m → F) (i : Fin m) (hi : i.val < k) (h0 : v i ≠ 0) :
    truncateDirection k v ≠ v := by
  intro h
  have hv := congrFun h i
  rw [discarded_direction_coordinate v i hi] at hv
  exact h0 hv.symm

end Papers.LowTotalDegree.BCSHalting
