module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite index budget for the greedy covering construction: a genuine
ordered trajectory reaches a terminal state in at most 8d updates when
each update increases its normalized potential by 1/(8d). -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyBudget

variable {α : Type*}

theorem chain_budget (d : ℕ) (hd : 0 < d) (step : α → α → Prop)
    (potential : α → ℝ) (hbox : ∀ x, potential x ∈ Set.Icc (0 : ℝ) 1)
    (hinc : ∀ {x y}, step x y → potential x + 1 / (8 * (d : ℝ)) ≤ potential y)
    (p : ℕ → α) (m : ℕ) (hp : ∀ i < m, step (p i) (p (i + 1))) : m ≤ 8 * d := by
  have hlim : ∀ i ≤ m, (i : ℝ) / (8 * d) ≤ potential (p i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, zero_div] using (hbox (p 0)).1
    | succ j hj =>
      intro hle
      have hlt : j < m := hle
      have ha := add_le_add_left (hj hlt.le) (1 / (8 * (d : ℝ)))
      rw [← add_div, ← Nat.cast_succ j] at ha
      exact ha.trans (hinc (hp j hlt))
  have h := (hlim m le_rfl).trans (hbox (p m)).2
  have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (d : ℝ))).mp h
  rw [one_mul] at hh
  exact_mod_cast hh

theorem terminal_chain (d : ℕ) (hd : 0 < d) (step : α → α → Prop)
    (potential : α → ℝ) (hbox : ∀ x, potential x ∈ Set.Icc (0 : ℝ) 1)
    (hinc : ∀ {x y}, step x y → potential x + 1 / (8 * (d : ℝ)) ≤ potential y) (a : α) :
    ∃ m ≤ 8 * d, ∃ p : ℕ → α, p 0 = a ∧ (∀ i < m, step (p i) (p (i + 1))) ∧
      ∀ x, ¬ step (p m) x := by
  classical
  let Runs (m : ℕ) := ∃ p : ℕ → α, p 0 = a ∧ ∀ i < m, step (p i) (p (i + 1))
  let m := Nat.findGreatest Runs (8 * d)
  have h0 : Runs 0 := ⟨fun _ => a, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  have hm : m ≤ 8 * d := Nat.findGreatest_le _
  obtain ⟨p, hp0, hp⟩ : Runs m := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨m, hm, p, hp0, hp, ?_⟩
  intro x hx
  let q (i : ℕ) := if i = m + 1 then x else p i
  have hq0 : q 0 = a := by simpa only [q, Nat.zero_ne_add_one, ite_false] using hp0
  have hq (i : ℕ) (hi : i < m + 1) : step (q i) (q (i + 1)) := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | he
    · have h1 : i ≠ m + 1 := by omega
      have h2 : i + 1 ≠ m + 1 := by omega
      simpa only [q, ite_eq_right h1, ite_eq_right h2] using hp i hil
    · subst i
      simpa only [q, Nat.ne_of_lt (Nat.lt_succ_self m), ite_false, ite_true] using hx
  have hm' := chain_budget d hd step potential hbox hinc q (m + 1) hq
  have he : m + 1 ≤ m := Nat.le_findGreatest hm' (show Runs (m + 1) from ⟨q, hq0, hq⟩)
  omega

end Papers.LowTotalDegree.BCSHalting.ALTGreedyBudget
