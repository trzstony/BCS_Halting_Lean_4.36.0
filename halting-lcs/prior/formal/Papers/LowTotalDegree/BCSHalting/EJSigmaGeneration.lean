module

public import Papers.LowTotalDegree.BCSHalting.EJDiagonalAssembly
public import Papers.LowTotalDegree.BCSHalting.MatrixGroupGeneration
import Mathlib.Tactic

/-! Equation (6.1) of EJ: the four concrete coefficients generate
the elementary group in every size at least three. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJSigmaGeneration

open CorrectedCodeMatrixAction EJDiagonalAssembly EJElementaryBlocks
open MatrixMachineWitness MatrixGroupGeneration FourRelatorCompiler RelatorExpr

variable {I : Type} [Fintype I] [DecidableEq I]

theorem root_mem_sigma_closure (hd : 3 ≤ Fintype.card I) (a : A) (i j : I) (hij : i ≠ j) :
    root i j hij a ∈ Subgroup.closure (Set.range (sigma (I := I))) := by
  classical
  let S := Subgroup.closure (Set.range (sigma (I := I)))
  obtain ⟨p, hp⟩ := expression_surjective a
  rw [← hp]
  clear hp a
  induction p generalizing i j with
  | one =>
    exact Subgroup.subset_closure ⟨(⟨(i, j), hij⟩, 0), rfl⟩
  | var g =>
    apply Subgroup.subset_closure
    refine ⟨(⟨(i, j), hij⟩, variableIndex g), ?_⟩
    change root i j hij (coeff (FreeAlgebra.ι (ZMod 2)) (variableIndex g)) =
      root i j hij (FreeAlgebra.ι (ZMod 2) g)
    rw [coeff_var]
  | add p q hp hq =>
    change root i j hij (p.polynomial + q.polynomial) ∈ S
    rw [root_add]
    exact S.mul_mem (hp i j hij) (hq i j hij)
  | sub p q hp hq =>
    change root i j hij (p.polynomial - q.polynomial) ∈ S
    rw [CharTwo.sub_eq_add, root_add]
    exact S.mul_mem (hp i j hij) (hq i j hij)
  | mul p q hp hq =>
    let t : Finset I := {i, j}
    have ht : t.card = 2 := by simp [t, hij]
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := t) (t := Finset.univ) (by simpa [ht] using (show 2 < Fintype.card I by omega))
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hk
    have hik : i ≠ k := fun e => hk (Or.inl e.symm)
    have hkj : k ≠ j := fun e => hk (Or.inr e)
    change root i j hij (p.polynomial * q.polynomial) ∈ S
    rw [← commutator_root_chain hik hkj hij]
    exact S.mul_mem (S.mul_mem (S.mul_mem (hp i k hik) (hq k j hkj)) (S.inv_mem (hp i k hik)))
      (S.inv_mem (hq k j hkj))

theorem sigma_generates (hd : 3 ≤ Fintype.card I) :
    Subgroup.closure (Set.range (sigma (I := I))) = ⊤ := by
  let S := Subgroup.closure (Set.range (sigma (I := I)))
  apply top_unique
  intro g _
  have hg : g.val ∈ elementary I A := g.property
  apply Subgroup.closure_induction (k := {u | ∃ (i j : I) (hij : i ≠ j) (a : A),
      u = FiniteMatrixSpecialization.transvectionUnit i j hij a})
    (p := fun u hu => (⟨u, hu⟩ : elementary I A) ∈ S) _ _ _ _ hg
  · rintro u ⟨i, j, hij, a, rfl⟩
    exact root_mem_sigma_closure hd a i j hij
  · exact S.one_mem
  · intro _ _ _ _ hx hy
    exact S.mul_mem hx hy
  · intro _ _ hx
    exact S.inv_mem hx

end Papers.LowTotalDegree.BCSHalting.EJSigmaGeneration
