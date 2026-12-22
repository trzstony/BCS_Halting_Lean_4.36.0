import NormalizedCenterWalk

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open Papers.LowTotalDegree.BCSHalting
open CenterSignRounding CenterMarkovNormalized Matrix Finset
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n] [Nonempty n]
  (A : Atoms J n)

theorem expect_scale {P : Type} [Fintype P] [Nonempty P] (g : P → ℝ) :
    2 * ∑ β, g β = (8 * (Fintype.card P : ℝ)) * ((𝔼 β, g β) / 4) := by
  rw [Fintype.expect_eq_sum_div_card]
  have hc : (Fintype.card P : ℝ) ≠ 0 := by positivity
  field_simp [hc]; ring

theorem pairCoeff_bound {P V : Type} [Fintype P] [Nonempty P] [Fintype V]
    (e : P → V → ℝ) (hn : ∀ p a, 0 ≤ e p a)
    (h : ∀ p a, e p a ≤ 2 * (𝔼 z : V, e p z)) (α : P) (a : V) :
    e α a ≤ (8 * (Fintype.card P : ℝ)) * ((𝔼 s : P × V, e s.1 s.2) / 4) := by
  let g (β : P) := 𝔼 z : V, e β z
  have hprod : (𝔼 s : P × V, e s.1 s.2) = 𝔼 β : P, g β := by
    simpa only [Finset.univ_product_univ] using
      Finset.expect_product (Finset.univ : Finset P) (Finset.univ : Finset V)
        (fun s => e s.1 s.2)
  have hs : g α ≤ ∑ β : P, g β :=
    Finset.single_le_sum (fun β _ => Finset.expect_nonneg (fun z _ => hn β z))
      (Finset.mem_univ α)
  rw [hprod, ← expect_scale]
  exact (h α a).trans (mul_le_mul_of_nonneg_left hs (by norm_num))

/-- Draw the pair and the coefficient independently and uniformly. The
cost of passing to one pair is precisely the number of pairs. -/
theorem worst_root_dirichlet {V P : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype P] [Nonempty P] {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (T : P → V →+ Additive (unitary (Matrix n n ℂ))) (f : J → ℂ) (α : P) (a : V) :
    rootEnergy (T α a).toMul (formComplex A f) ≤
      (8 * (Fintype.card P : ℝ)) *
        WeightedInvariant.dirichletSq (w A (fun s : P × V => (T s.1 s.2).toMul)) f := by
  let U₁ : P × V → unitary (Matrix n n ℂ) := fun s => (T s.1 s.2).toMul
  change rootEnergy (T α a).toMul (formComplex A f) ≤
    (8 * (Fintype.card P : ℝ)) * WeightedInvariant.dirichletSq (w A U₁) f
  rw [dirichlet_complex A U₁ f]
  exact pairCoeff_bound (fun β z => rootEnergy (T β z).toMul (formComplex A f))
    (fun _ _ => rootEnergy_nonneg _ _) (fun β z => rootEnergy_uniform b (T β) (formComplex A f) z) α a

end

end HaltingLCS.CenterWalk
