import BinaryCanonicalLaw
import BinaryDetectingFourier
import Mathlib.Tactic

/-! Coordinate transport and the scalar consequences of the Hilbert
shift inequality. The final corner representation argument must supply
the pointwise increment approximation; it is not assumed automatic. -/

noncomputable section

namespace HaltingLCS.DetectingSupport

open Finset
open scoped BigOperators

variable {Ω V H : Type*} [Fintype Ω] [Fintype V]
  [AddCommGroup V] [Module (ZMod 2) V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The same Fourier estimate on the original coefficient space,
without sampling a different law or choosing a different shift. -/
theorem hilbert_shift_detecting_basis {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hdet : Detecting p s) (f : V → H) (a : V) :
    (𝔼 x : V, ‖f (x + a) - f x‖ ^ 2) ≤
      p⁻¹ * (𝔼 z : Ω, 𝔼 x : V, ‖f (x + s z) - f x‖ ^ 2) := by
  let _ : DecidableEq (Fin d) := Classical.decEq _
  let e := b.equivFun
  let f' := fun x => f (e.symm x)
  have he (h : V) :
      (𝔼 x : V, ‖f (x + h) - f x‖ ^ 2) =
        𝔼 x : Bits (Fin d), ‖f' (x + e h) - f' x‖ ^ 2 := by
    apply Fintype.expect_equiv e.toEquiv
    intro x
    change ‖f (x + h) - f x‖ ^ 2 =
      ‖f (e.symm (e x + e h)) - f (e.symm (e x))‖ ^ 2
    rw [← e.map_add, e.symm_apply_apply, e.symm_apply_apply]
  have hdet' := detecting_equiv s p hdet e
  simpa only [he] using hilbert_shift_detecting (fun z => e (s z)) p hp hdet' f' (e a)

/-- Quantitative interface for the corner shift comparison. It suffices
to supply one squared-increment error bound uniform in the shift and
base point; the Fourier step multiplies it by exactly 1 + p⁻¹. -/
theorem approximate_shift_uniformity [Nonempty Ω] {d : ℕ}
    (b : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hdet : Detecting p s)
    (f : V → H) (D : V → ℝ) (ε : ℝ)
    (hε : ∀ a x, |‖f (x + a) - f x‖ ^ 2 - D a| ≤ ε) (a : V) :
    D a ≤ p⁻¹ * (𝔼 z : Ω, D (s z)) + (1 + p⁻¹) * ε := by
  let M := fun a => 𝔼 x : V, ‖f (x + a) - f x‖ ^ 2
  have lower (a : V) : D a - ε ≤ M a := by
    rw [← Fintype.expect_const (ι := V) (D a - ε)]
    exact expect_le_expect fun x _ => by
      have h := (abs_le.mp (hε a x)).1
      linarith
  have upper (a : V) : M a ≤ D a + ε := by
    rw [← Fintype.expect_const (ι := V) (D a + ε)]
    exact expect_le_expect fun x _ => by
      have h := (abs_le.mp (hε a x)).2
      linarith
  have hM : M a ≤ p⁻¹ * (𝔼 z : Ω, M (s z)) :=
    hilbert_shift_detecting_basis b s p hp hdet f a
  have hav : (𝔼 z : Ω, M (s z)) ≤ (𝔼 z : Ω, D (s z)) + ε := by
    rw [← Fintype.expect_const (ι := Ω) ε, ← expect_add_distrib]
    exact expect_le_expect fun z _ => upper (s z)
  have hend := hM.trans (mul_le_mul_of_nonneg_left hav (inv_nonneg.mpr hp.le))
  rw [mul_add] at hend
  linarith only [lower a, hend, show (1+p⁻¹)*ε = ε + p⁻¹*ε by ring]

omit [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] in
/-- Iterating coordinate comparisons gives the full two-variable
bound, with no factor depending on the support or its smallest mass. -/
theorem two_variable_uniformity {Ξ W : Type*} [Fintype Ξ]
    (s : Ω → V) (t : Ξ → W) (D : V → W → ℝ)
    (A B δ ε : ℝ) (hA : 0 ≤ A)
    (hf : ∀ a b, D a b ≤ A * (𝔼 z : Ω, D (s z) b) + δ)
    (hg : ∀ a b, D a b ≤ B * (𝔼 z : Ξ, D a (t z)) + ε)
    (a : V) (b : W) :
    D a b ≤ A*B * (𝔼 z : Ω, 𝔼 y : Ξ, D (s z) (t y)) +
      A * (𝔼 _ : Ω, ε) + δ := by
  have hab : (𝔼 z : Ω, D (s z) b) ≤
      B * (𝔼 z : Ω, 𝔼 y : Ξ, D (s z) (t y)) + (𝔼 _ : Ω, ε) := by
    rw [mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun z _ => hg (s z) b
  calc
    D a b ≤ A * (𝔼 z : Ω, D (s z) b) + δ := hf a b
    _ ≤ A * (B * (𝔼 z : Ω, 𝔼 y : Ξ, D (s z) (t y)) + (𝔼 _ : Ω, ε)) + δ :=
      add_le_add (mul_le_mul_of_nonneg_left hab hA) le_rfl
    _ = _ := by ring

end HaltingLCS.DetectingSupport
