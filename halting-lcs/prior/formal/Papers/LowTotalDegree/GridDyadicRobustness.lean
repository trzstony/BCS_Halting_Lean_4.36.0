module

public import Papers.LowTotalDegree.GridFourGroupRecurrence
public import Papers.LowTotalDegree.GridRSTwoGeometry
import Mathlib.Tactic

/-! The dyadic robustness induction decreases the number of original
coordinates by half, with exactly two grouped hyperplane restrictions. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {A K : Type} [Fintype A] [Nonempty A] [Field K] [Fintype K]

set_option linter.unusedFintypeInType false in
-- The smaller plane applies the finite-field minimum construction.
theorem dyadic_uniform_robustness
    (C : Submodule K (A → K)) (hConst : ∀ a, (fun _ => a) ∈ C)
    (code : Finset (A → K)) (hc : code.Nonempty)
    (m : ℕ) (hm : 0 < m) (α : ℝ) (hα : 0 ≤ α) (hSmall : 64 * (m : ℝ) * α ≤ 1)
    (hDist : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (base : UniformRobustness C code hc (Fin 2) 32)
    (t : ℕ) (hPad : 2 ^ (t + 1) ≤ 2 * m) :
    UniformRobustness C code hc (Fin (2 ^ (t + 1))) (32 * 169 ^ t) := by
  classical
  induction t with
  | zero => simpa using base
  | succ t ih =>
    let b := 2 ^ t
    have hb : 0 < b := pow_pos (by decide) _
    have h4 : 4 * b = 2 ^ (t + 1 + 1) := by simp only [b, pow_succ]; ring
    have h2 : 2 * b = 2 ^ (t + 1) := by simp only [b, pow_succ]; ring
    have hPad' : b * 4 ≤ 2 * m := by omega
    have hPrev : 2 ^ (t + 1) ≤ 2 * m := by omega
    have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hScale := mul_le_mul_of_nonneg_right hM hα
    have hPos : (0 : ℝ) < 1 - α := by linarith only [hSmall, hScale]
    let B := tensorGridSubmodule C (Fin b)
    let : Nonempty (Fin b) := Fintype.card_pos_iff.mp (by simpa using hb)
    have hDB : ∀ f ∈ B, ∀ g ∈ B, f ≠ g → (1 - α) ^ b ≤ distance f g :=
      grouped_distance_at_least C α hPos.le hDist b
    obtain ⟨d, hd₀, hd₁, hd, hDC⟩ :=
      exists_distance_count_lower (↑B : Set ((Fin b → A) → K)) ((1 - α) ^ b)
        (pow_pos hPos b) (pow_le_one₀ hPos.le (by linarith)) hDB
    have hCard (i : Fin 4) (j : FreeDirections i) :
        Fintype.card (FreeDirections j × Fin b) = 2 ^ (t + 1) := by
      rw [Fintype.card_prod, Fintype.card_congr (nestedFreeGroups i j), second_free_card,
        Fintype.card_fin, h2]
    have hHalf (i : Fin 4) (j : FreeDirections i) :
        UniformRobustness C code hc (FreeDirections j × Fin b) (32 * 169 ^ t) := by
      let e := Fintype.equivOfCardEq (hCard i j |>.trans (Fintype.card_fin _).symm)
      exact (uniform_robustness_reindex e C code hc _).mpr (ih hPrev)
    have hThree := grouped_hyperplane_factor (Fin b → A) m b 3 d α hα hSmall hm (by omega) hd
    have hFour := grouped_hyperplane_factor (Fin b → A) m b 4 d α hα hSmall hm hPad' hd
    have hSub (f g : B) (hne : f ≠ g) :
        (univ.filter (fun x => f.val x = g.val x)).card + d ≤ Fintype.card (Fin b → A) :=
      hDC f.val f.property g.val g.property (fun he => hne (Subtype.ext he))
    have hGrouped := four_group_robustness C hConst code hc hd₀ hd₁ hSub
      hThree hFour (32 * 169 ^ t) hHalf
    let e : Fin 4 × Fin b ≃ Fin (2 ^ (t + 1 + 1)) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin, h4])
    have hout := (uniform_robustness_reindex e C code hc _).mp hGrouped
    convert hout using 1
    rw [pow_succ]
    ring

end Papers.LowTotalDegree.Grid
