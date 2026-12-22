module

public import Papers.LowTotalDegree.BCSHalting.CVYFullWordWalk
public import Papers.LowTotalDegree.BCSHalting.CVYDepth
import Mathlib.Tactic

/-! Explicit terminal relator support and full-support law. Empty path
words are replaced by a fixed generator square, whose defect is nonnegative. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullTerminalSupport

open Cslib Finset CVYFullWordWalk
open scoped BigOperators

variable {S R I K A : Type}

abbrev PairTag (I K : Type) (j : ℕ) := I × History K j × History K j
abbrev TerminalTag (S I K : Type) (j : ℕ) := S ⊕ PairTag I K j

def square (s : S) : Word S := [(s, false), (s, false)]

def stays (k : K) (j : ℕ) : History K j := fun _ => (0, k, false, false, false)

@[simp] theorem sample_stays (G : RotationMap I K) (label : I → S ⊕ R)
    (rel : R → Word S) (i : I) (k : K) (j : ℕ) : sample G label rel j i (stays k j) = [] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (0 : Fin 4).val < 2 := by decide
    exact (by
      change sample G label rel (j + 1) i (stays k (j + 1)) = []
      simp only [sample, stays, h, ite_true]
      exact ih)

theorem sample_insert_once (G : RotationMap I K) (label : I → S ⊕ R)
    (rel : R → Word S) (i : I) (k : K) (j : ℕ) (r : R) (hl : label i = .inr r) :
    sample G label rel (j + 1) i (Fin.cons (3, k, false, true, false) (stays k j)) = rel r := by
  have h₁ : ¬ (3 : Fin 4).val < 2 := by decide
  have h₂ : ¬ (3 : Fin 4).val = 2 := by decide
  simp only [sample, Fin.cons_zero, Fin.cons_succ, h₁, h₂, ite_false, hl, oriented,
    Bool.false_eq_true, ite_true, sample_stays, List.append_nil]

theorem base_word_in_pairs (G : RotationMap I K) (label : I → S ⊕ R)
    (rel : R → Word S) (r : R) (i : I) (k : K) (j : ℕ) (hl : label i = .inr r) :
    ∃ h h' : History K (j + 1), samplePair G label rel (j + 1) i h h' = rel r := by
  refine ⟨stays k (j + 1), Fin.cons (3, k, false, true, false) (stays k j), ?_⟩
  rw [samplePair, sample_stays, sample_insert_once G label rel i k j r hl]
  rfl

def terminalWord [DecidableEq S] (G : RotationMap I K) (label : I → S ⊕ R)
    (rel : R → Word S) (s₀ : S) (j : ℕ) (t : TerminalTag S I K j) : Word S :=
  t.elim square fun a =>
    let w := samplePair G label rel j a.1 a.2.1 a.2.2
    if w = [] then square s₀ else w

variable [Fintype S] [DecidableEq S] [Fintype I] [Fintype K] [Nonempty S] [Nonempty I] [Nonempty K]

def terminalSupport (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (s₀ : S) (j : ℕ) : Finset (Word S) :=
  Finset.univ.image (terminalWord G label rel s₀ j)

def tagMass (p : ℝ) (j : ℕ) (a : TerminalTag S I K j) : ℝ :=
  a.elim (fun _ => p / (Fintype.card S : ℝ)) (fun _ => (1 - p) / (Fintype.card (PairTag I K j) : ℝ))

def wordMass (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S) (s₀ : S)
    (p : ℝ) (j : ℕ) (w : Word S) : ℝ :=
  ∑ a, if terminalWord G label rel s₀ j a = w then tagMass (S := S) p j a else 0

omit [DecidableEq S] in
theorem tagMass_pos (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) (j : ℕ) (a : TerminalTag S I K j) :
    0 < tagMass p j a := by
  cases a with
  | inl s => exact div_pos hp (by positivity)
  | inr a => exact div_pos (sub_pos.mpr hp₁) (by positivity)

omit [DecidableEq S] in
theorem tagMass_sum (p : ℝ) (j : ℕ) :
    (∑ a : TerminalTag S I K j, tagMass p j a) = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [tagMass, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
  ring

omit [Nonempty S] [Nonempty I] [Nonempty K] in
theorem support_sum_push (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (s₀ : S) (p : ℝ) (j : ℕ) (f : Word S → ℝ) :
    (∑ w ∈ terminalSupport G label rel s₀ j, wordMass G label rel s₀ p j w * f w) =
      ∑ a, tagMass (S := S) p j a * f (terminalWord G label rel s₀ j a) := by
  simp only [wordMass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq]
  have ha : terminalWord G label rel s₀ j a ∈ terminalSupport G label rel s₀ j :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  simp only [ha, ite_true]

theorem wordMass_probability (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (s₀ : S) (p : ℝ) (j : ℕ) :
    (∑ w ∈ terminalSupport G label rel s₀ j, wordMass G label rel s₀ p j w) = 1 := by
  simpa only [mul_one, tagMass_sum] using support_sum_push G label rel s₀ p j (fun _ => 1)

theorem wordMass_pos (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (s₀ : S) (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) (j : ℕ) (w : Word S)
    (hw : w ∈ terminalSupport G label rel s₀ j) : 0 < wordMass G label rel s₀ p j w := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hw
  have h : tagMass (S := S) p j a ≤ wordMass G label rel s₀ p j w := by
    unfold wordMass
    let f (b : TerminalTag S I K j) :=
      if terminalWord G label rel s₀ j b = w then tagMass (S := S) p j b else 0
    have hsum : f a ≤ ∑ b, f b := Finset.single_le_sum (f := f)
      (fun b _ => by
        unfold f
        split
        · exact (tagMass_pos p hp hp₁ j b).le
        · exact le_rfl) (Finset.mem_univ a)
    simpa only [f, ha, ite_true] using hsum
  exact (tagMass_pos p hp hp₁ j a).trans_le h

omit [Nonempty S] [Nonempty I] [Nonempty K] in
theorem old_relator_in_support (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (s₀ : S) (k : K) (j : ℕ) (r : R) (i : I) (hl : label i = .inr r) (hr : rel r ≠ []) :
    rel r ∈ terminalSupport G label rel s₀ (j + 1) := by
  obtain ⟨h, h', hh⟩ := base_word_in_pairs G label rel r i k j hl
  exact Finset.mem_image.mpr ⟨.inr (i, h, h'), Finset.mem_univ _, by
    simp only [terminalWord, Sum.elim_inr, hh, hr, ite_false]⟩

omit [Nonempty S] [Nonempty I] [Nonempty K] in
theorem support_card (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (s₀ : S) (j : ℕ) : (terminalSupport G label rel s₀ j).card ≤
      Fintype.card S + Fintype.card I * (32 * Fintype.card K) ^ (2 * j) := by
  calc
    _ ≤ (Finset.univ : Finset (TerminalTag S I K j)).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_univ, Fintype.card_sum, sample_space_card]

omit [Nonempty S] [Nonempty I] [Nonempty K] in
theorem support_length (G : RotationMap I K) (label : I → S ⊕ R) (rel : R → Word S)
    (s₀ : S) (j L : ℕ) (hL : 0 < L) (hRel : ∀ r, (rel r).length ≤ L)
    (w : Word S) (hw : w ∈ terminalSupport G label rel s₀ j) : w.length ≤ max 2 (4 * L * j) := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
  cases a with
  | inl s => exact le_max_left _ _
  | inr a =>
    change (if samplePair G label rel j a.1 a.2.1 a.2.2 = [] then square s₀
      else samplePair G label rel j a.1 a.2.1 a.2.2).length ≤ _
    split
    · exact le_max_left _ _
    · exact (samplePair_length G label rel L hL hRel j a.1 a.2.1 a.2.2).trans (le_max_right _ _)

omit [Nonempty S] [Nonempty I] [Nonempty K] in
theorem support_trivial [Group A] (gen : S → A) (G : RotationMap I K)
    (label : I → S ⊕ R) (rel : R → Word S) (s₀ : S)
    (hSq : ∀ s, gen s * gen s = 1) (hRel : ∀ r, eval gen (rel r) = 1)
    (j : ℕ) (w : Word S) (hw : w ∈ terminalSupport G label rel s₀ j) : eval gen w = 1 := by
  have hs (s : S) : eval gen (square s) = 1 := by
    change gen s * (gen s * 1) = 1
    rw [mul_one, hSq]
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
  cases a with
  | inl s => exact hs s
  | inr a =>
    change eval gen (if samplePair G label rel j a.1 a.2.1 a.2.2 = [] then square s₀
      else samplePair G label rel j a.1 a.2.1 a.2.2) = 1
    split
    · exact hs s₀
    · exact samplePair_trivial gen G label rel hRel j a.1 a.2.1 a.2.2

end Papers.LowTotalDegree.BCSHalting.CVYFullTerminalSupport
