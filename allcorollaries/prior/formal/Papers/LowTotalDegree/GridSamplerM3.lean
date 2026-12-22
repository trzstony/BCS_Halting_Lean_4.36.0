module

public import Papers.LowTotalDegree.GridSupportVariation
import Mathlib.Tactic

/-! Compose the grid variance with the compressed M3 estimate for the
actual axis and ordered independent point samplers. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators MatrixOrder ComplexOrder

variable {A S N B G U : Type} [Fintype A] [Nonempty A] [Fintype S]
  [Fintype N] [Fintype B] [Fintype G] [Fintype U] {m : ℕ}

/-- Produce the actual residual M3 budget from the one-point lift
estimates, with no shared legal block in the independent-pair branch. -/
theorem grid_sampler_m3 [DecidableEq N] [DecidableEq S] [DecidableEq B] [DecidableEq G]
    (hm : 0 < m) (base : A) {Code : Set (A → S)}
    (VA : Fin m → Point m A → Matrix U N ℂ) (hVA : ∀ i q, (VA i q)ᴴ * VA i q = 1)
    (word : Fin m → Point m A → U → A → S) (hword : ∀ i q j, word i q j ∈ Code)
    (VP : OrderedPoints m A → Matrix (N × G) N ℂ) (hVP : ∀ t, (VP t)ᴴ * VP t = 1)
    (f g : OrderedPoints m A → G → S)
    (M : Point m A → S → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (J : Matrix N B ℂ) (hJ : Jᴴ * J = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) {Z : Matrix B B ℂ} (hZ : Z.IsHermitian)
    (hcap : (X * X - J * (Z * Z) * Jᴴ).PosSemidef)
    {α ε θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : ∀ f ∈ Code, ∀ g ∈ Code, f ≠ g → 1 - α ≤ distance f g)
    (hsmall : 64 * (m : ℝ) * α ≤ 1) (hθ : θ ≤ 2 * √ε)
    (hpair :
      meanHS (fun t a => localDilationError (VP t) (groupedE (f t) a) (M t.1 a) * X) +
      meanHS (fun t a => localDilationError (VP t) (groupedE (g t) a) (M t.2 a) * X) ≤ 2 * θ) :
    let p (_ : Point m A) := (Fintype.card (Point m A) : ℝ)⁻¹
    let e := blockDefect p M X
    let axis (t : AxisSingle m A) := axisKey base t.1 t.2
    let lab (t : AxisSingle m A) j := word t.1 (axis t) j (t.2 t.1)
    (m : ℝ) * e ≤ 2 * ε →
    meanHS (fun (t : AxisSingle m A) a =>
      localDilationError (VA t.1 (axis t)) (symbolProjector (lab t) a) (CFC.sqrt (M t.2 a)) * X)
      ≤ √(2 * e) →
    meanHS (fun (t : AxisSingle m A) a =>
      localDilationError (VA t.1 (axis t)) (symbolProjector (lab t) a) (M t.2 a) * X) ≤ √e →
    GridResidualM3 p (fun q a => Jᴴ * M q a * J) Z ε := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
  let p (_ : Point m A) := (Fintype.card (Point m A) : ℝ)⁻¹
  let K q a := CFC.sqrt (M q a)
  let PL (t : OrderedPoints m A) (j : N × G) := f t j.2
  let PR (t : OrderedPoints m A) (j : N × G) := g t j.2
  dsimp only
  intro he hAK hAM
  have hp : ∑ q, p q = 1 := by simp [p, nsmul_eq_mul, Fintype.card_ne_zero]
  have hK q a : (K q a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hKs q a : K q a * K q a = M q a :=
    CFC.sqrt_mul_sqrt_self _ ((hM q).1 a).nonneg
  have hKc q : ∑ a, K q a * K q a = 1 := by simpa only [hKs] using (hM q).2
  have hSq (q : Point m A) : (1 - ∑ a, M q a * M q a).PosSemidef := by
    rw [← (hM q).2, ← sum_sub_distrib]
    exact posSemidef_sum _ fun a _ => grid_povm_effect_minus_square (hM q) a
  apply grid_ordered_pair_residual_m3 M hM J hJ VP hVP f g hX hZ hcap hsmall hθ hpair
  apply grid_variation_restrict_to_support p M J hJ VP f g hcap
  intro L _ W hl hr
  have hv := grid_lift_variation hm base VA hVA word hword VP hVP PL PR M K
    (fun q a => ((hM q).1 a).isHermitian) hSq hK hKc hX W hl hr
    (d := ∑ i, blockDefect p M (W i)) hα hα1 hC he hθ
  have haxis : (𝔼 t : AxisSingle m A, ∑ i, ∑ b, ∑ c, if b ≠ c then
      rectSquare (K t.2 b * W i * K t.2 c) else 0) ≤ ∑ i, blockDefect p M (W i) := by
    rw [Fintype.expect_prod_type]
    simp only [Fintype.expect_const, grid_uniform_expect_sum]
    exact le_of_eq (defect_masked_single p hp M K hK hKs (fun q => (hM q).2) W)
  have hpair' :
      meanHS (fun t a => localDilationError (VP t) (symbolProjector (PL t) a) (M t.1 a) * X) +
      meanHS (fun t a => localDilationError (VP t) (symbolProjector (PR t) a) (M t.2 a) * X)
      ≤ 2 * θ := by
    have heq (k : G → S) (a : S) :
        groupedE (N := N) k a = symbolProjector (fun j : N × G => k j.2) a := by
      ext i j
      by_cases hij : i = j <;>
        simp [groupedE, symbolProjector, hij]
    simp only [PL, PR, ← heq]
    exact hpair
  exact hv haxis hAK hAM hpair'

end Papers.LowTotalDegree.Grid
