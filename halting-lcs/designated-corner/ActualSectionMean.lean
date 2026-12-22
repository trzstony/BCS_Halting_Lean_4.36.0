import ActualSelectedRelativeCommutant

set_option autoImplicit false

/-! The coefficient-varying sections are uniformly tested by the
original exact additive families, before the polar compression. -/
namespace HaltingLCS.ActualSelectedBlock

open Matrix Finset
open HaltingLCS.CenterWalk
open Papers.LowTotalDegree.BCSHalting
open BlockDiagonalGap CornerLocalConjugation
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype K] [Nonempty K]
local notation "M₀" => Matrix I I ℂ

omit [Fintype K] [Nonempty K] in
theorem cutEnergy_uniform_root {e : ℕ} (b : Module.Basis (Fin e) (ZMod 2) V)
    (U : V →+ Additive (unitary M₀)) {Q : M₀} (hQ : 0 < Q.trace.re)
    (X : M₀) (a : V) :
    cutEnergy Q (U a).toMul X ≤ 2 * (𝔼 z : V, cutEnergy Q (U z).toMul X) := by
  have hd : 0 < (Fintype.card I : ℝ) := by positivity
  have he (U : unitary M₀) :
      cutEnergy Q U X = ((Fintype.card I : ℝ) / Q.trace.re) * rootEnergy U X := by
    rw [cutEnergy, rootEnergy, CornerLocalConjugation.comm, div_pow, div_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt hd.le]
    field_simp
  simp only [he, ← Finset.mul_expect]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (rootEnergy_uniform b U X a) (by positivity)

/-- Use the product of a fixed list of root kinds and auxiliary letters
with the full coefficient law. An auxiliary letter is repeated at every
coefficient, so its weight cannot shrink with the coefficient dimension. -/
theorem mixed_sections_uniform {e : ℕ} (b : Module.Basis (Fin e) (ZMod 2) V)
    (U : K → V → unitary M₀)
    (hU : ∀ k, (∃ T : V →+ Additive (unitary M₀), ∀ a, U k a = (T a).toMul) ∨
      (∃ T : unitary M₀, ∀ a, U k a = T))
    {Q : M₀} (hQ : 0 < Q.trace.re) (X : M₀) (s : K × V) :
    cutEnergy Q (U s.1 s.2) X ≤
      (2 * Fintype.card K : ℝ) * (𝔼 z : K × V, cutEnergy Q (U z.1 z.2) X) := by
  classical
  let E (k : K) := 𝔼 v : V, cutEnergy Q (U k v) X
  have hE (k : K) : 0 ≤ E k := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  have hs : cutEnergy Q (U s.1 s.2) X ≤ 2 * E s.1 := by
    rcases hU s.1 with ⟨T,hT⟩ | ⟨T,hT⟩
    · simpa only [E,hT] using cutEnergy_uniform_root b T hQ X s.2
    · simp only [E,hT,Fintype.expect_const]
      nlinarith only [show 0 ≤ cutEnergy Q T X from sq_nonneg _]
  have hm : (𝔼 z : K × V, cutEnergy Q (U z.1 z.2) X) = 𝔼 k : K, E k := by
    simpa only [E, Finset.univ_product_univ] using
      Finset.expect_product (Finset.univ : Finset K) (Finset.univ : Finset V)
        (fun z => cutEnergy Q (U z.1 z.2) X)
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  rw [hm, Fintype.expect_eq_sum_div_card]
  have he : (2 * Fintype.card K : ℝ) * ((∑ k : K, E k) / Fintype.card K) =
      2 * ∑ k : K, E k := by
    field_simp
  rw [he]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ => hE k) (Finset.mem_univ s.1)) (by norm_num))

end
end HaltingLCS.ActualSelectedBlock
