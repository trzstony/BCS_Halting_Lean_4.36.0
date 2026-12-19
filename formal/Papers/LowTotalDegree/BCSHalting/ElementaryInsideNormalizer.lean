module

public import Papers.LowTotalDegree.BCSHalting.ElementaryBlockColumns
import Mathlib.Tactic

/-! Roots supported entirely inside a distinguished coordinate span
normalize the span's pointwise stabilizer. Together with the upper
and complementary factors, this is the elementary-group part of
normalization by the binary setwise stabilizer. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryInsideNormalizer

open CorrectedCodeMatrixAction ElementaryBlockColumns

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A]

private theorem conj_mem_closure_of_generators {G : Type} [Group G] (s : Set G) (g : G)
    (h : ∀ y ∈ s, g * y * g⁻¹ ∈ Subgroup.closure s)
    {x : G} (hx : x ∈ Subgroup.closure s) : g * x * g⁻¹ ∈ Subgroup.closure s := by
  have hh : Subgroup.closure s ≤ (Subgroup.closure s).comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).mpr h
  exact hh hx

private theorem conj_inside_root_of_outside_root {D : Set I} {k l i j : I}
    (hkl : k ≠ l) (hij : i ≠ j) (hk : k ∈ D) (hj : j ∉ D)
    (a b : A) : root k l hkl b * root i j hij a * (root k l hkl b)⁻¹ ∈ outside D := by
  by_cases hl : l = i
  · subst l
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    let y := root k i hkl b
    let x := root i j hij a
    let z := root k j hkj (b * a)
    have hChain : y * x = z * (x * y) := root_chain k i j hkl hkj hij b a
    have he : y * x * y⁻¹ = z * x := by rw [hChain]; group
    change y * x * y⁻¹ ∈ outside D
    rw [he]
    exact Subgroup.mul_mem _ (outside_of_root hkj hj (b * a)) (outside_of_root hij hj a)
  · have hjk : j ≠ k := fun h => hj (h.symm ▸ hk)
    rw [root_commute k l i j hkl hij hl hjk b a, mul_assoc, mul_inv_cancel, mul_one]
    exact outside_of_root hij hj a

theorem conj_inside_root_of_outside {D : Set I} {k l : I}
    (hkl : k ≠ l) (hk : k ∈ D) (b : A) {x : elementary I A} (hx : x ∈ outside D) :
    root k l hkl b * x * (root k l hkl b)⁻¹ ∈ outside D := by
  apply conj_mem_closure_of_generators _ (root k l hkl b) _ hx
  rintro _ ⟨i, j, hij, hj, a, rfl⟩
  exact conj_inside_root_of_outside_root hkl hij hk hj a b

/-- The actual inside elementary subgroup normalizes the outside-root
subgroup. No condition on the coefficient ring besides being a ring. -/
theorem inside_le_normalizer_outside (D : Set I) :
    (diagonal (A := A) Dᶜ) ≤
      Subgroup.normalizer (↑(outside (A := A) D) : Set (elementary I A)) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨k, l, hkl, hk, _, b, rfl⟩
  change ¬ k ∉ D at hk
  classical
  have hk' : k ∈ D := not_not.mp hk
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · exact conj_inside_root_of_outside hkl hk' b
  · intro hx
    let g := root k l hkl b
    have hx' := conj_inside_root_of_outside hkl hk' (-b) hx
    rw [← root_inv] at hx'
    change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ outside D at hx'
    rwa [show g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x by group] at hx'

end Papers.LowTotalDegree.BCSHalting.ElementaryInsideNormalizer
