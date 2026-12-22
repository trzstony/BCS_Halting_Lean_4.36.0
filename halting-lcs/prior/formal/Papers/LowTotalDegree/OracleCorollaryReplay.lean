module

public import Papers.LowTotalDegree.OracleCorollaryEffects
import Mathlib.Tactic

/-! A finite interactive transcript represented by its prefix effects.
Refining a prefix uses only the visible history and the next verifier message.
This is precisely the consistency of sequential local quantum instruments. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J Coin Msg R : Type} [Fintype I] [Fintype J] [DecidableEq I]

/-- Visible messages and replies, in chronological order. -/
abbrev History (Msg R : Type) := List (Msg × R)

/-- A quantum transcript prefix has one effect depending only on its visible
history. For any next verifier message its response effects sum to that
prefix effect. -/
structure PrefixEffects (Msg R I : Type) [Fintype I] [DecidableEq I] [Fintype R] where
  effect : History Msg R → Matrix I I ℂ
  nonneg : ∀ h, 0 ≤ effect h
  empty : effect [] = 1
  complete : ∀ h m, (∑ a, effect (h ++ [(m, a)])) = effect h

/-- The visible transcript produced by a reply string. Only the verifier's
message function sees the private coins. -/
def view (next : Coin → History Msg R → Msg) (c : Coin) (t : List R) : History Msg R :=
  t.foldl (fun h a => h ++ [(next c h, a)]) []

/-- Probability of a reply string from a classical response rule depending
only on visible history and current verifier message. -/
noncomputable def replay (next : Coin → History Msg R → Msg)
    (policy : History Msg R → Msg → R → ℝ) (c : Coin) (t : List R) : ℝ :=
  (t.foldl (fun (q : History Msg R × ℝ) a =>
    (q.1 ++ [(next c q.1, a)], q.2 * policy q.1 (next c q.1) a)) ([],1)).2

theorem view_snoc (next : Coin → History Msg R → Msg) (c : Coin) (t : List R) (a : R) :
    view next c (t ++ [a]) = view next c t ++ [(next c (view next c t), a)] := by
  simp only [view, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem replay_view (next : Coin → History Msg R → Msg)
    (policy : History Msg R → Msg → R → ℝ) (c : Coin) (t : List R) :
    (t.foldl (fun (q : History Msg R × ℝ) a =>
      (q.1 ++ [(next c q.1, a)], q.2 * policy q.1 (next c q.1) a)) ([],1)).1 = view next c t := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t a ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, view_snoc, ih]

theorem replay_snoc (next : Coin → History Msg R → Msg)
    (policy : History Msg R → Msg → R → ℝ) (c : Coin) (t : List R) (a : R) :
    replay next policy c (t ++ [a]) =
      replay next policy c t * policy (view next c t) (next c (view next c t)) a := by
  simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil, replay_view]

variable [Fintype R]

open Classical in
/-- With Bob's fixed outcome effect Q, child weights are conditional
probabilities. Unreachable prefixes get an arbitrary fixed legal reply. -/
noncomputable def conditionalReply (ρ : Matrix (I × J) (I × J) ℂ)
    (E : PrefixEffects Msg R I) (Q : Matrix J J ℂ) (fallback : R)
    (h : History Msg R) (m : Msg) (a : R) : ℝ :=
  if born ρ (E.effect h) Q = 0 then if a = fallback then 1 else 0 else
    born ρ (E.effect (h ++ [(m, a)])) Q / born ρ (E.effect h) Q

theorem conditionalReply_nonneg {ρ : Matrix (I × J) (I × J) ℂ} (hρ : ρ.PosSemidef)
    (E : PrefixEffects Msg R I) {Q : Matrix J J ℂ} (hQ : 0 ≤ Q) (fallback : R)
    (h : History Msg R) (m : Msg) (a : R) :
    0 ≤ conditionalReply ρ E Q fallback h m a := by
  unfold conditionalReply
  split_ifs <;> try norm_num
  exact div_nonneg (born_nonneg hρ (E.nonneg _) hQ) (born_nonneg hρ (E.nonneg _) hQ)

theorem conditionalReply_normalized (ρ : Matrix (I × J) (I × J) ℂ)
    (E : PrefixEffects Msg R I) (Q : Matrix J J ℂ) (fallback : R)
    (h : History Msg R) (m : Msg) :
    ∑ a, conditionalReply ρ E Q fallback h m a = 1 := by
  classical
  by_cases H : born ρ (E.effect h) Q = 0
  · simp [conditionalReply, H]
  · simp only [conditionalReply, ite_eq_right H, ← sum_div, ← born_sum_left univ, E.complete,
      div_self H]

/-- Conditioning on the entire Bob table gives a fixed classical response
rule, valid at all histories, reproducing the probability of each transcript.
In particular it does not reveal the private coins of the verifier. -/
theorem replay_eq_conditional_born {ρ : Matrix (I × J) (I × J) ℂ} (hρ : ρ.PosSemidef)
    (E : PrefixEffects Msg R I) {Q : Matrix J J ℂ} (hQ : 0 ≤ Q)
    (hOutcome : 0 < born ρ 1 Q) (fallback : R)
    (next : Coin → History Msg R → Msg) (c : Coin) (t : List R) :
    replay next (conditionalReply ρ E Q fallback) c t =
      born ρ (E.effect (view next c t)) Q / born ρ 1 Q := by
  induction t using List.reverseRecOn with
  | nil => simp [replay, view, E.empty, hOutcome.ne']
  | append_singleton t a ih =>
    rw [replay_snoc, view_snoc, ih]
    let h := view next c t
    let m := next c h
    by_cases hz : born ρ (E.effect h) Q = 0
    · have hsum : ∑ b, born ρ (E.effect (h ++ [(m, b)])) Q = 0 := by
        rw [← born_sum_left univ, E.complete, hz]
      have hchild : born ρ (E.effect (h ++ [(m, a)])) Q = 0 := by
        apply le_antisymm _ (born_nonneg hρ (E.nonneg _) hQ)
        rw [← hsum]
        exact single_le_sum (f := fun b : R => born ρ (E.effect (h ++ [(m,b)])) Q)
          (fun b _ => born_nonneg hρ (E.nonneg (h ++ [(m,b)])) hQ) (mem_univ a)
      change born ρ (E.effect h) Q / born ρ 1 Q * conditionalReply ρ E Q fallback h m a =
        born ρ (E.effect (h ++ [(m,a)])) Q / born ρ 1 Q
      simp [hz, hchild]
    · change born ρ (E.effect h) Q / born ρ 1 Q * conditionalReply ρ E Q fallback h m a =
        born ρ (E.effect (h ++ [(m,a)])) Q / born ρ 1 Q
      rw [conditionalReply, ite_eq_right hz]
      field_simp

end Papers.LowTotalDegree.OracleCorollary
