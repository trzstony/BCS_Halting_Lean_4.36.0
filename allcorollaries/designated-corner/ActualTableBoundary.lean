import ActualBinaryBoundary
import FiveFamilies

set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.ActualCornerErrors
open Matrix
open Papers.LowTotalDegree.BCSHalting BaseRestrictionGap HaltingLCSCornerBoundary
open HaltingLCSExtendTable HaltingLCS.LiteralTests

noncomputable section
variable (r : ℕ) (hr : 4 < r)

def elementaryTable (p : TopPair r) : Table r :=
  SpecialLinearGroup.transvection p.property 1

include hr in
/-- Over F₂ a diagonal determinant-one element is the identity and
each nonzero elementary coefficient is one. Use Mathlib's exact
elimination induction, rather than searching for generators. -/
theorem binarySL_positive_word (g : Table r) :
    ∃ word : List (TopPair r), (word.map (elementaryTable r)).prod = g := by
  let : Nontrivial (Fin r) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro h
    have he := congrArg Fin.val h
    change 0 = 1 at he
    omega⟩⟩
  have hbit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  refine SpecialLinearGroup.diagonal_transvection_induction'
    (fun g : Table r => ∃ w : List (TopPair r), (w.map (elementaryTable r)).prod = g) g ?_ ?_ ?_
  · intro i j hij c hc
    have h1 := (hbit c).resolve_left hc
    subst c
    refine ⟨[], ?_⟩
    apply Subtype.ext
    change (1 : Matrix (Fin r) (Fin r) (ZMod 2)) = _
    rw [SpecialLinearGroup.diag2n_coe]
    simp
  · intro i j hij c
    rcases hbit c with rfl | rfl
    · exact ⟨[], (SpecialLinearGroup.transvection_coeff_zero hij).symm⟩
    · exact ⟨[⟨(i,j),hij⟩], by simp [elementaryTable]⟩
  · rintro A B ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u++v, by rw [List.map_append,List.prod_append,hu,hv]⟩

def binaryWord (g : Table r) : List (TopPair r) := (binarySL_positive_word r hr g).choose

theorem binaryWord_value (g : Table r) : ((binaryWord r hr g).map (elementaryTable r)).prod = g :=
  (binarySL_positive_word r hr g).choose_spec

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

theorem binary_corner_bound (e : M) (he : e ≠ 0) (hE : e.IsHermitian) (hee : e*e = e)
    (B : Table r → U n) (ε η β : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hm : ∀ g h, atCorner e ((B (g*h) : M) - ((B g * B h : U n) : M)) ‖e‖ ≤ ε)
    (h₁ : atCorner e ((B 1 : M) - 1) ‖e‖ ≤ η)
    (hElem : ∀ p, boundary e ‖e‖ (B (elementaryTable r p)) ≤ β)
    (g : Table r) :
    boundary e ‖e‖ (B g) ^ 2 ≤
      2 * (((binaryWord r hr g).length : ℝ) * β) ^ 2 +
      4 * (((binaryWord r hr g).length : ℝ) * ε + η) ^ 2 := by
  have h := binary_entry_boundary e he hE hee B ε η β hε hη hβ hm h₁
    ((binaryWord r hr g).map (elementaryTable r))
    (fun s hs => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hs
      exact hElem p)
  rwa [binaryWord_value, List.length_map] at h

end
end HaltingLCS.ActualCornerErrors

#print axioms HaltingLCS.ActualCornerErrors.binarySL_positive_word
#print axioms HaltingLCS.ActualCornerErrors.binary_corner_bound
