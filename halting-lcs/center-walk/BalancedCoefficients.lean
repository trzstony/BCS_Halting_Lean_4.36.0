import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open Finset

variable {N d : ℕ}

/-- Use a complete pass through all coefficients before starting the
next pass. The last pass may be incomplete. -/
def cyclicLabel (hd : 0 < d) (s : Fin N) : Fin d := ⟨s.val % d, Nat.mod_lt _ hd⟩

theorem cyclic_fiber_lower (hd : 0 < d) (a : Fin d) :
    N / d ≤ #{s ∈ (Finset.univ : Finset (Fin N)) | cyclicLabel hd s = a} := by
  let F := {s : Fin N // cyclicLabel hd s = a}
  let f : Fin (N / d) → F := fun k =>
    ⟨⟨k.val * d + a.val, by
      have h₁ : k.val * d + a.val < (k.val + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left a.isLt _
      have h₂ : (k.val + 1) * d ≤ N / d * d :=
        Nat.mul_le_mul_right d (Nat.succ_le_of_lt k.isLt)
      exact h₁.trans_le (h₂.trans (Nat.div_mul_le_self N d))⟩,
      Fin.ext (Nat.mul_add_mod_of_lt a.isLt)⟩
  have h := Fintype.card_le_of_injective f (by
    intro i j hij
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd
      (Nat.add_right_cancel (congrArg (fun x : F => x.val.val) hij)))
  simpa only [F, Fintype.card_fin, Fintype.card_subtype] using h

theorem cyclic_fiber_upper (hd : 0 < d) (a : Fin d) :
    #{s ∈ (Finset.univ : Finset (Fin N)) | cyclicLabel hd s = a} ≤ N / d + 1 := by
  let F := {s : Fin N // cyclicLabel hd s = a}
  let f : F → Fin (N / d + 1) := fun s =>
    ⟨s.val.val / d, Nat.lt_succ_of_le (Nat.div_le_div_right s.val.isLt.le)⟩
  have h := Fintype.card_le_of_injective f (by
    intro i j hij
    have hdiv := congrArg Fin.val hij
    have hmodi := congrArg Fin.val i.property
    have hmodj := congrArg Fin.val j.property
    apply Subtype.ext
    apply Fin.ext
    rw [← Nat.div_add_mod' i.val.val d, ← Nat.div_add_mod' j.val.val d]
    rw [show i.val.val / d = j.val.val / d from hdiv,
      show i.val.val % d = a.val from hmodi, show j.val.val % d = a.val from hmodj])
  simpa only [F, Fintype.card_fin, Fintype.card_subtype] using h

/-- The exact one-half and two frequency bounds, for every auxiliary
dimension at least the number of coefficients. -/
theorem cyclic_frequency (hd : 0 < d) (hle : d ≤ N) (a : Fin d) :
    let m := (#{s ∈ (Finset.univ : Finset (Fin N)) | cyclicLabel hd s = a} : ℝ)
    (1 : ℝ) / (2 * d) ≤ m / N ∧ m / N ≤ 2 / d := by
  let m := #{s ∈ (Finset.univ : Finset (Fin N)) | cyclicLabel hd s = a}
  have h₁ : N / d ≤ m := cyclic_fiber_lower hd a
  have h₂ : m ≤ N / d + 1 := cyclic_fiber_upper hd a
  have hdiv : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hle)
  have hmod : N % d < d := Nat.mod_lt _ hd
  have hsplit := Nat.div_add_mod' N d
  have hLower : N ≤ 2 * d * m := by
    have hmod' : N % d ≤ N / d * d :=
      hmod.le.trans (by simpa using Nat.mul_le_mul_right d hdiv)
    have hmul := Nat.mul_le_mul_right d h₁
    rw [show 2 * d * m = 2 * (m * d) by ac_rfl]
    omega
  have hUpper : m * d ≤ 2 * N := by
    have hm := Nat.mul_le_mul_right d h₂
    rw [Nat.add_mul, Nat.one_mul] at hm
    have hh := Nat.div_mul_le_self N d
    omega
  change (1 : ℝ) / (2 * d) ≤ (m : ℝ) / N ∧ (m : ℝ) / N ≤ 2 / d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (0 : ℝ) < N := by exact_mod_cast (hd.trans_le hle)
  constructor
  · apply (div_le_div_iff₀ (by positivity) hN').mpr
    simp only [one_mul]
    exact_mod_cast hLower.trans_eq (Nat.mul_comm (2 * d) m)
  · apply (div_le_div_iff₀ hN' hd').mpr
    exact_mod_cast hUpper

end HaltingLCS.CenterWalk
