module

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! The actual CVY word walk uses a finite uniform ticket at each depth:
two stay branches, one graph move, and one local branch. The three bits
control orientation and the two independent midpoint insertions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullWordWalk

open Cslib Finset

variable {S R I K A : Type}

abbrev Letter (S : Type) := S × Bool
abbrev Word (S : Type) := List (Letter S)
abbrev Ticket (K : Type) := Fin 4 × K × Bool × Bool × Bool
abbrev History (K : Type) (j : ℕ) := Fin j → Ticket K

def flip (a : Letter S) : Letter S := (a.1, !a.2)

def invWord (r : Word S) : Word S := (r.map flip).reverse

@[simp] theorem invWord_length (r : Word S) : (invWord r).length = r.length := by
  simp [invWord]

def signed [Group A] (U : S → A) (a : Letter S) : A :=
  if a.2 then (U a.1)⁻¹ else U a.1

theorem signed_flip [Group A] (U : S → A) (a : Letter S) :
    signed U (flip a) = (signed U a)⁻¹ := by
  rcases a with ⟨s, b⟩
  cases b <;> simp [signed, flip]

def eval [Group A] (U : S → A) (r : Word S) : A := (r.map (signed U)).prod

@[simp] theorem eval_empty [Group A] (U : S → A) : eval U [] = 1 := rfl

theorem eval_append [Group A] (U : S → A) (r s : Word S) :
    eval U (r ++ s) = eval U r * eval U s := by
  simp only [eval, List.map_append, List.prod_append]

theorem eval_inv [Group A] (U : S → A) (r : Word S) : eval U (invWord r) = (eval U r)⁻¹ := by
  rw [eval, invWord, List.map_reverse, List.map_map, eval, List.prod_inv_reverse, List.map_map]
  congr 2
  apply congrArg (fun f => r.map f)
  funext a
  exact signed_flip U a

def oriented (w : Word S) (b : Bool) : Word S := if b then invWord w else w

theorem oriented_length (w : Word S) (b : Bool) : (oriented w b).length = w.length := by
  cases b <;> simp [oriented]

theorem oriented_eval_of_one [Group A] (U : S → A) (w : Word S) (h : eval U w = 1) (b : Bool) :
    eval U (oriented w b) = 1 := by
  cases b <;> simp [oriented, eval_inv, h]

def sample (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S) :
    (j : ℕ) → I → History K j → Word S
  | 0, _, _ => []
  | j + 1, i, h =>
    let p := h 0
    let rest : History K j := fun k => h k.succ
    if p.1.val < 2 then sample G label rel j i rest
    else if p.1.val = 2 then sample G label rel j (G.neighbor i p.2.1) rest
    else
      let recurse := sample G label rel j i rest
      match label i with
      | .inl s => (s, p.2.2.1) :: recurse ++ [flip (s, p.2.2.1)]
      | .inr r =>
        let w := oriented (rel r) p.2.2.1
        (if p.2.2.2.1 then w else []) ++ recurse ++
          (if p.2.2.2.2 then invWord w else [])

set_option maxHeartbeats 650000 in
-- Analyze the four ticket classes and the two optional insertions.
theorem sample_length (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (L : ℕ) (hL : 0 < L) (hRel : ∀ r, (rel r).length ≤ L)
    (j : ℕ) (i : I) (h : History K j) : (sample G label rel j i h).length ≤ 2 * L * j := by
  induction j generalizing i with
  | zero => simp [sample]
  | succ j ih =>
    simp only [sample, Nat.mul_succ]
    split
    · exact (ih _ _).trans (Nat.le_add_right _ _)
    · split
      · exact (ih _ _).trans (Nat.le_add_right _ _)
      · split
        · simp only [List.length_cons, List.length_append, List.length_nil]
          have hb := ih i (fun k => h k.succ)
          omega
        · rename_i r hr
          have hb := ih i (fun k => h k.succ)
          have hl (b c : Bool) :
              (if b then oriented (rel r) c else []).length ≤ L := by
            cases b <;> simp [oriented_length, hRel r]
          have hrLen (b c : Bool) :
              (if b then invWord (oriented (rel r) c) else []).length ≤ L := by
            cases b <;> simp [oriented_length, hRel r]
          have hleft := hl (h 0).2.2.2.1 (h 0).2.2.1
          have hright := hrLen (h 0).2.2.2.2 (h 0).2.2.1
          simp only [List.length_append]
          omega

set_option maxHeartbeats 650000 in
-- Each insertion is a group relator, or a generator conjugation.
theorem sample_trivial [Group A] (U : S → A) (G : RotationMap I K)
    (label : I → S ⊕ R) (rel : R → Word S) (hRel : ∀ r, eval U (rel r) = 1)
    (j : ℕ) (i : I) (h : History K j) : eval U (sample G label rel j i h) = 1 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    simp only [sample]
    split
    · exact ih _ _
    · split
      · exact ih _ _
      · split
        · rename_i s hs
          let a : Letter S := (s, (h 0).2.2.1)
          have he : eval U [a] = signed U a := by simp only [eval, List.map_cons,
            List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          change eval U ([a] ++ sample G label rel j i (fun k => h k.succ) ++ [flip a]) = 1
          have hf : eval U [flip a] = (signed U a)⁻¹ := by
            simp only [eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one, signed_flip]
          rw [eval_append, eval_append, he, hf, ih, mul_one, mul_inv_cancel]
        · rename_i r hr
          let w := oriented (rel r) (h 0).2.2.1
          have hw : eval U w = 1 := oriented_eval_of_one U (rel r) (hRel r) _
          have hleft (b : Bool) : eval U (if b then w else []) = 1 := by
            cases b <;> simp [hw]
          have hright (b : Bool) : eval U (if b then invWord w else []) = 1 := by
            cases b <;> simp [eval_inv, hw]
          change eval U ((if (h 0).2.2.2.1 then w else []) ++
            sample G label rel j i (fun k => h k.succ) ++
            (if (h 0).2.2.2.2 then invWord w else [])) = 1
          rw [eval_append, eval_append, hleft, hright, ih, one_mul, one_mul]

def samplePair (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (j : ℕ) (i : I) (h h' : History K j) : Word S :=
  invWord (sample G label rel j i h) ++ sample G label rel j i h'

theorem samplePair_length (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (L : ℕ) (hL : 0 < L) (hRel : ∀ r, (rel r).length ≤ L)
    (j : ℕ) (i : I) (h h' : History K j) :
    (samplePair G label rel j i h h').length ≤ 4 * L * j := by
  have h₁ := sample_length G label rel L hL hRel j i h
  have h₂ := sample_length G label rel L hL hRel j i h'
  simp only [samplePair, List.length_append, invWord_length]
  linarith only [h₁, h₂]

theorem samplePair_trivial [Group A] (U : S → A) (G : RotationMap I K)
    (label : I → S ⊕ R) (rel : R → Word S) (hRel : ∀ r, eval U (rel r) = 1)
    (j : ℕ) (i : I) (h h' : History K j) : eval U (samplePair G label rel j i h h') = 1 := by
  simp only [samplePair, eval_append, eval_inv, sample_trivial U G label rel hRel,
    inv_one, one_mul]

theorem ticket_card [Fintype K] : Fintype.card (Ticket K) = 32 * Fintype.card K := by
  simp only [Ticket, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem sample_space_card [Fintype I] [Fintype K] (j : ℕ) :
    Fintype.card (I × History K j × History K j) =
      Fintype.card I * (32 * Fintype.card K) ^ (2 * j) := by
  rw [Fintype.card_prod, Fintype.card_prod]
  simp only [History, Fintype.card_fun, Fintype.card_fin, ticket_card, two_mul, pow_add]

end Papers.LowTotalDegree.BCSHalting.CVYFullWordWalk
