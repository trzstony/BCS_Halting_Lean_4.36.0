module

public import Papers.LowTotalDegree.BCSHalting.PrecisionPOneWords
import Mathlib.Tactic

/-! The P₁ letter subgroup is exactly the elementary subgroup omitting the
first column, rather than an approximation of that group. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionPOneGroup

open MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch
open MatrixSOSKazhdanInputs PrecisionGateLists PrecisionPOneWords FiniteMatrixSpecialization

noncomputable def pOneElementary (n : ℕ) : Subgroup (G n) :=
  Subgroup.closure {g | ∃ (i j : Fin (n + 3)) (hij : i ≠ j), j ≠ 0 ∧ ∃ a : A,
    g = transvectionUnit (top n i) (top n j) ((top n).injective.ne hij) a}

theorem pOne_group (n : ℕ) : group (n + 1) (pOneLabel (n + 1)) = pOneElementary (n + 1) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨⟨⟨⟨i, j⟩, hij⟩, c⟩, hj⟩, rfl⟩
    exact Subgroup.subset_closure ⟨i, j, hij, hj, coeff (FreeAlgebra.ι (ZMod 2)) c, rfl⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hij, hj, a, rfl⟩
    obtain ⟨p, rfl⟩ := expression_surjective a
    have hp : algebraEquiv.symm (ExecutableFreePolynomial.value (evaluate p)) = p.polynomial := by
      apply algebraEquiv.injective
      rw [algebraEquiv.apply_symm_apply, polynomial_to_model, evaluate_exact]
    have hh := value_mem_closure (letter (n + 1) (pOneLabel (n + 1)))
      (pOneWord n hij hj (evaluate p))
    rw [pOneWord_value, hp] at hh
    exact hh

end Papers.LowTotalDegree.BCSHalting.PrecisionPOneGroup
