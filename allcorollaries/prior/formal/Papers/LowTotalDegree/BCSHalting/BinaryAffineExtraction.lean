module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! Output extraction for the extended-field affine predicate. A binary
linear functional sends the nonzero offset scale to one. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BinaryAffineExtraction

variable {I J V : Type*} [Fintype I] [AddCommGroup V] [Module (ZMod 2) V]

/-- If an extended answer satisfies the scaled affine equation, applying a
single binary functional to both answers preserves every coordinate. -/
theorem exists_extract (r : V) (hr : r ≠ 0) :
    ∃ φ : V →ₗ[ZMod 2] ZMod 2, φ r = 1 ∧
      ∀ (L : J → I → ZMod 2) (c : J → ZMod 2) (a : I → V) (b : J → V),
        (∀ j, b j = (∑ i, (L j i) • a i) + (c j) • r) →
        ∀ j, φ (b j) = (∑ i, L j i * φ (a i)) + c j := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hr
  refine ⟨φ, hφ, ?_⟩
  intro L c a b h j
  rw [h j, map_add, map_sum]
  simp only [LinearMap.map_smul, smul_eq_mul, hφ, mul_one]

end Papers.LowTotalDegree.BCSHalting.BinaryAffineExtraction
