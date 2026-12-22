import BinaryDetectingLaws
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Hilbert-valued shift estimates from the detecting law. -/

noncomputable section

namespace HaltingLCS.DetectingSupport

open Papers.LowTotalDegree.BCSHalting.TraceCharacter
open Finset
open scoped BigOperators InnerProductSpace

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Bits (I : Type*) := I → ZMod 2

def pairing (u : Bits I) : Bits I →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, u i * x i
  map_add' x y := by simp [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pairing_ne_zero (u : Bits I) (hu : u ≠ 0) : pairing u ≠ 0 := by
  classical
  intro h
  apply hu
  funext i
  have he := LinearMap.congr_fun h (Pi.single i (1 : ZMod 2))
  simpa [pairing, Pi.single_apply] using he

theorem character_shift_square (u a : Bits I) :
    (vectorSign u a - 1) ^ 2 = 4 * hit (pairing u a) := by
  rw [vectorSign_dotProduct, Algebra.trace_self]
  change (bitSign (pairing u a) - 1) ^ 2 = _
  have hz (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hz (pairing u a) with h | h <;> rw [h] <;> norm_num [bitSign, hit,
    show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]

open Classical in
theorem expect_character_pair (u v : Bits I) :
    (𝔼 x : Bits I, vectorSign u x * vectorSign v x) = if u = v then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_vectorSign_pair]
  by_cases h : u = v <;> simp [h]

open Classical in
/-- Orthogonal Fourier synthesis in any real inner-product space. -/
theorem hilbert_synthesis (v : Bits I → H) :
    (𝔼 x : Bits I, ‖∑ a : Bits I, vectorSign a x • v a‖ ^ 2) = ∑ a, ‖v a‖ ^ 2 := by
  classical
  have expand (x : Bits I) :
      ‖∑ a : Bits I, vectorSign a x • v a‖ ^ 2 =
        ∑ a : Bits I, ∑ b : Bits I, (vectorSign a x * vectorSign b x) * ⟪v a, v b⟫_ℝ := by
    conv_lhs => rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [real_inner_comm]
  simp_rw [expand, expect_sum_comm, ← expect_mul, expect_character_pair, ite_mul, one_mul, zero_mul]
  simp

open Classical in
/-- Exact Hilbert-valued Fourier shift formula, with the manuscript's
factor of four and no assumptions on the value-space function. -/
theorem hilbert_shift (f : Bits I → H) (a : Bits I) :
    (𝔼 x : Bits I, ‖f (x + a) - f x‖ ^ 2) =
      ∑ u : Bits I, 4 * hit (pairing u a) * ‖coeff f u‖ ^ 2 := by
  classical
  have expand (x : Bits I) :
      f (x + a) - f x =
        ∑ u : Bits I, vectorSign u x • ((vectorSign u a - 1) • coeff f u) := by
    conv_lhs => rw [← invert f (x+a), ← invert f x]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    rw [vectorSign_add, sub_smul, smul_sub, smul_smul, one_smul]
  simp only [expand]
  rw [hilbert_synthesis]
  apply sum_congr rfl
  intro u _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, character_shift_square]

open Classical in
/-- Pointwise version of the supremum inequality in Halting-LCS,
uniform in the space, the law, and every Hilbert-valued function. -/
theorem hilbert_shift_detecting {Ω : Type*} [Fintype Ω] (s : Ω → Bits I)
    (p : ℝ) (hp : 0 < p) (hdet : Detecting p s) (f : Bits I → H) (a : Bits I) :
    (𝔼 x : Bits I, ‖f (x + a) - f x‖ ^ 2) ≤
      p⁻¹ * (𝔼 z : Ω, 𝔼 x : Bits I, ‖f (x + s z) - f x‖ ^ 2) := by
  classical
  simp_rw [hilbert_shift, expect_sum_comm, mul_sum, ← expect_mul]
  apply sum_le_sum
  intro u _
  rw [← mul_expect]
  by_cases hu : u = 0
  · have hz (b : Bits I) : hit (pairing u b) = 0 := by simp [hu, hit, pairing]
    simp_rw [hz]
    simp
  · have hbase : p ≤ 𝔼 z : Ω, hit (pairing u (s z)) := hdet _ (pairing_ne_zero u hu)
    have hhit : hit (pairing u a) ≤ 1 := by unfold hit; split <;> norm_num
    have hsmall : hit (pairing u a) ≤ p⁻¹ * (𝔼 z : Ω, hit (pairing u (s z))) := by
      calc
        _ ≤ 1 := hhit
        _ = p⁻¹ * p := (inv_mul_cancel₀ hp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hp.le)
    convert mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ 4 * ‖coeff f u‖ ^ 2 by positivity) using 1 <;> ring

end HaltingLCS.DetectingSupport
