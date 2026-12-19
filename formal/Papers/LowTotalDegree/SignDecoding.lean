module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Decoding a table of signs

The sign alphabet lemma in Proposition 4.2 of `revised/tensor-stability.tex`. A uniform
Boolean signing distinguishes two different symbols with probability one half, and any
nearest encoded symbol transforms a sign error into a symbol error at cost at most four.
-/

@[expose] public section

namespace Papers.LowTotalDegree.SignDecoding

open Finset

variable {Sig : Type*} [Fintype Sig] [DecidableEq Sig]

/-- Uniform Hamming distance between two Boolean strings. -/
noncomputable def distance (w v : (Sig → Bool) → Bool) : ℝ :=
  (∑ σ, if w σ ≠ v σ then (1 : ℝ) else 0) / Fintype.card (Sig → Bool)

lemma distance_nonneg (w v : (Sig → Bool) → Bool) : 0 ≤ distance w v := by
  unfold distance
  exact div_nonneg (sum_nonneg fun σ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

lemma distance_comm (w v : (Sig → Bool) → Bool) : distance w v = distance v w := by
  unfold distance
  simp only [ne_comm]

lemma distance_triangle (w v u : (Sig → Bool) → Bool) :
    distance w u ≤ distance w v + distance v u := by
  unfold distance
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg _)
  by_cases h₁ : w σ = v σ <;> by_cases h₂ : v σ = u σ
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [← h₂, h₁]
  · have hn : u σ ≠ v σ := Ne.symm h₂
    by_cases h₃ : w σ = u σ <;> norm_num [h₁, h₂, h₃, hn]

/-- Encode a symbol by its evaluation on all Boolean signings. -/
def encode (a : Sig) (σ : Sig → Bool) : Bool := σ a

omit [Fintype Sig] in
/-- Flip the sign on exactly one coordinate. -/
def flip (a : Sig) : (Sig → Bool) ≃ (Sig → Bool) where
  toFun σ b := if b = a then !σ b else σ b
  invFun σ b := if b = a then !σ b else σ b
  left_inv σ := by funext b; by_cases h : b = a <;> simp [h]
  right_inv σ := by funext b; by_cases h : b = a <;> simp [h]

/-- A fixed-point-free exchange of agreement and disagreement makes the distance exactly half. -/
theorem distance_encode {a b : Sig} (hab : a ≠ b) :
    distance (encode a) (encode b) = 1 / 2 := by
  let g : (Sig → Bool) → ℝ := fun σ => if σ a ≠ σ b then 1 else 0
  have hcomp (σ : Sig → Bool) : g σ + g (flip a σ) = 1 := by
    unfold g flip
    simp only [Equiv.coe_fn_mk, ite_true, ne_eq, hab.symm, ite_false]
    cases σ a <;> cases σ b <;> norm_num
  have he : (∑ σ, g (flip a σ)) = ∑ σ, g σ :=
    Fintype.sum_equiv (flip a) _ _ (fun _ => rfl)
  have h : ((Fintype.card (Sig → Bool) : ℕ) : ℝ) = (∑ σ, g σ) + ∑ σ, g σ := by
    calc
      _ = ∑ _σ : Sig → Bool, (1 : ℝ) := by simp
      _ = ∑ σ, (g σ + g (flip a σ)) := sum_congr rfl fun σ _ => (hcomp σ).symm
      _ = _ := by rw [Finset.sum_add_distrib, he]
  change (∑ σ, g σ) / Fintype.card (Sig → Bool) = _
  have hc : (0 : ℝ) < Fintype.card (Sig → Bool) := by exact_mod_cast Fintype.card_pos
  apply (div_eq_iff hc.ne').mpr
  linarith

/-- Choose a symbol whose encoded sign string is closest to the given table row. -/
theorem exists_nearest [Nonempty Sig] (w : (Sig → Bool) → Bool) :
    ∃ a : Sig, ∀ b, distance w (encode a) ≤ distance w (encode b) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image univ (fun a => distance w (encode a)) univ_nonempty
  exact ⟨a, fun b => ha b (mem_univ _)⟩

/-- Any wrong nearest symbol costs at least a quarter of the sign probability. -/
theorem symbolDisagreement_le (w : (Sig → Bool) → Bool) {a b : Sig}
    (hmin : distance w (encode a) ≤ distance w (encode b)) :
    (if a ≠ b then (1 : ℝ) else 0) ≤ 4 * distance w (encode b) := by
  split_ifs with h
  · have htri := distance_triangle (encode a) w (encode b)
    rw [distance_comm (encode a) w, distance_encode h] at htri
    linarith
  · exact mul_nonneg (by norm_num) (distance_nonneg _ _)

end Papers.LowTotalDegree.SignDecoding
