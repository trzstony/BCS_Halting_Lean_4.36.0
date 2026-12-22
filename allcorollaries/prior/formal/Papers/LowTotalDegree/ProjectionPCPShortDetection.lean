module

public import Papers.LowTotalDegree.ProjectionPCPShortVerifier
import Mathlib.Tactic

/-! A uniformly sampled nonzero mask detects two unequal binary vectors
with probability at least one-half. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortDetection

open Finset Matrix ProjectionPCPShortTables
open BCSHalting.RecoveryPuncturedDesign
open scoped BigOperators

variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem traceWord_inj : Function.Injective (traceWord (I := J) (F := Bit)) := by
  classical
  intro a b h
  funext i
  let e : J → Bit := Pi.single i 1
  have he : e ≠ 0 := by
    intro he
    have hi := congrFun he i
    simp [e] at hi
  have h₀ := congrFun h (⟨e, he⟩ : Point J Bit)
  simpa [traceWord, e, dotProduct_single] using h₀

private theorem flip_predicate :
    ∀ a b x y : Bit, x ≠ y → (a + x ≠ b + y ↔ a = b) := by
  decide +kernel

private theorem flip_bit (a b x y : Bit) (h : x ≠ y) :
    (if a + x ≠ b + y then (1 : ℝ) else 0) =
      1 - (if a ≠ b then 1 else 0) := by
  by_cases hab : a = b <;> simp [flip_predicate a b x y h, hab, h]

theorem full_detection (a b : J → Bit) (h : a ≠ b) :
    (∑ x : J → Bit, if a ⬝ᵥ x ≠ b ⬝ᵥ x then (1 : ℝ) else 0) =
      (Fintype.card (J → Bit) : ℝ) / 2 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! hAll
    exact h (funext hAll)
  let e : J → Bit := Pi.single i 1
  let f (x : J → Bit) : ℝ := if a ⬝ᵥ x ≠ b ⬝ᵥ x then 1 else 0
  have hFlip (x) : f (x + e) = 1 - f x := by
    simpa only [f, dotProduct_add, e, dotProduct_single, mul_one] using
      flip_bit (a ⬝ᵥ x) (b ⬝ᵥ x) (a i) (b i) hi
  have hSum : ∑ x, f x = ∑ x, (1 - f x) := by
    simp_rw [← hFlip]
    exact (Equiv.sum_comp (Equiv.addRight e) f).symm
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hSum
  change ∑ x, f x = _
  linarith only [hSum]

theorem punctured_detection (a b : J → Bit) (h : a ≠ b) :
    (1 : ℝ) / 2 ≤ 𝔼 x : Point J Bit, if a ⬝ᵥ x.val ≠ b ⬝ᵥ x.val then (1 : ℝ) else 0 := by
  let f (x : J → Bit) : ℝ := if a ⬝ᵥ x ≠ b ⬝ᵥ x then 1 else 0
  have hsub (x : J → Bit) : x ∈ (univ.erase 0 : Finset (J → Bit)) ↔ x ≠ 0 := by simp
  have hs : (∑ x : Point J Bit, f x.val) = ∑ x ∈ (univ.erase 0 : Finset (J → Bit)), f x :=
    (sum_subtype _ hsub f).symm
  have hzero : f 0 = 0 := by simp [f]
  have hFull : (∑ x ∈ (univ.erase 0 : Finset (J → Bit)), f x) = ∑ x : J → Bit, f x := by
    simpa only [hzero, add_zero] using sum_erase_add univ f (mem_univ (0 : J → Bit))
  have hnonempty : Nonempty (Point J Bit) := by
    by_cases ha : a = 0
    · exact ⟨⟨b, fun hb => h (ha.trans hb.symm)⟩⟩
    · exact ⟨⟨a, ha⟩⟩
  have hp : (0 : ℝ) < Fintype.card (Point J Bit) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hnonempty
  have hc : (Fintype.card (Point J Bit) : ℝ) ≤ Fintype.card (J → Bit) := by
    exact_mod_cast Fintype.card_subtype_le (fun x : J → Bit => x ≠ 0)
  change (1 : ℝ) / 2 ≤ 𝔼 x : Point J Bit, f x.val
  rw [Fintype.expect_eq_sum_div_card, hs, hFull, full_detection a b h, le_div_iff₀ hp]
  linarith only [hc]

end Papers.LowTotalDegree.ProjectionPCPShortDetection
