import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.Normed.Group.Real

/-! Finite-window version of the binary character degree argument in §6.1.
The cap is one greater than the largest tested length. The resulting comparison
and tie tests depend on finitely many word evaluations when the coefficient
space is finite. No probability measure on an infinite dual is needed here. -/

namespace HaltingLCS.SpectralRoots.LinearShearDegrees

open scoped BigOperators

abbrev Character (R : Type*) [Ring R] [Algebra (ZMod 2) R] := R →ₗ[ZMod 2] ZMod 2

variable {R : Type*} [Ring R] [Algebra (ZMod 2) R]
variable (D : Submodule (ZMod 2) R)

def wordValue {D : Submodule (ZMod 2) R} (w : List D) : R := (w.map Subtype.val).prod

@[simp] theorem wordValue_nil : wordValue ([] : List D) = (1 : R) := rfl

@[simp] theorem wordValue_cons (a : D) (w : List D) :
    wordValue (a :: w) = (a : R) * wordValue w := rfl

theorem eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx := ZMod.val_lt x
  rcases (show x.val = 0 ∨ x.val = 1 by omega) with h | h
  · exact Or.inl ((ZMod.val_injective 2) (h.trans ZMod.val_zero.symm))
  · exact Or.inr ((ZMod.val_injective 2) (h.trans (ZMod.val_one 2).symm))

private theorem eq_zero_if_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 :=
  (eq_zero_or_one x).resolve_right h

def witness (f : Character R) (n : ℕ) : Prop :=
  ∃ w : List D, w.length = n ∧ f (wordValue w) = 1

noncomputable def cappedLevel (n : ℕ) (f : Character R) : ℕ := by
  classical
  exact if H : ∃ k, k ≤ n ∧ witness D f k then Nat.find H else n + 1

theorem cappedLevel_le_cap (n : ℕ) (f : Character R) :
    cappedLevel D n f ≤ n + 1 := by
  classical
  unfold cappedLevel
  split
  · rename_i H
    exact (Nat.find_spec H).1.trans (Nat.le_succ _)
  · exact le_rfl

theorem cappedLevel_le_of_word {n : ℕ} {f : Character R} (w : List D)
    (hw : w.length ≤ n) (hf : f (wordValue w) = 1) :
    cappedLevel D n f ≤ w.length := by
  classical
  have H : ∃ k, k ≤ n ∧ witness D f k := ⟨w.length, hw, w, rfl, hf⟩
  simpa only [cappedLevel, dite_eq_left H] using
    (Nat.find_min' H (show w.length ≤ n ∧ witness D f w.length from ⟨hw,w,rfl,hf⟩))

theorem cappedLevel_witness {n : ℕ} {f : Character R}
    (h : cappedLevel D n f ≤ n) :
    witness D f (cappedLevel D n f) := by
  classical
  by_cases H : ∃ k, k ≤ n ∧ witness D f k
  · rw [cappedLevel, dite_eq_left H]
    exact (Nat.find_spec H).2
  · simp [cappedLevel, H] at h

theorem zero_below {n : ℕ} {f : Character R} (w : List D)
    (hw : w.length < cappedLevel D n f) :
    f (wordValue w) = 0 := by
  apply eq_zero_if_ne_one
  intro hn
  have hcap := cappedLevel_le_cap D n f
  have hp := cappedLevel_le_of_word D (n := n) w (by omega) hn
  omega

theorem le_cappedLevel_of_zero {n k : ℕ} {f : Character R} (hk : k ≤ n + 1)
    (hz : ∀ w : List D, w.length < k → f (wordValue w) = 0) :
    k ≤ cappedLevel D n f := by
  by_contra! h
  obtain ⟨w, hw, hf⟩ := cappedLevel_witness D (f := f) (n := n) (by omega)
  rw [hz w (by omega)] at hf
  exact zero_ne_one hf

theorem cappedLevel_congr {n : ℕ} {f g : Character R}
    (h : ∀ w : List D, w.length ≤ n → f (wordValue w) = g (wordValue w)) :
    cappedLevel D n f = cappedLevel D n g := by
  apply le_antisymm
  · apply le_cappedLevel_of_zero D (cappedLevel_le_cap D n f)
    intro w hw
    rw [← h w (by have := cappedLevel_le_cap D n f; omega)]
    exact zero_below D w hw
  · apply le_cappedLevel_of_zero D (cappedLevel_le_cap D n g)
    intro w hw
    rw [h w (by have := cappedLevel_le_cap D n g; omega)]
    exact zero_below D w hw

theorem cappedLevel_eq_zero_iff {n : ℕ} {f : Character R} :
    cappedLevel D n f = 0 ↔ f 1 = 1 := by
  constructor
  · intro h
    obtain ⟨w, hw, hf⟩ := cappedLevel_witness D (f := f) (n := n) (by omega)
    have he : w = [] := List.length_eq_zero_iff.mp (hw.trans h)
    simpa [he] using hf
  · intro h
    exact Nat.eq_zero_of_le_zero (cappedLevel_le_of_word D [] (Nat.zero_le _) h)

noncomputable def pairLevel (n : ℕ) (p : Character R × Character R) : ℕ :=
  min (cappedLevel D n p.1) (cappedLevel D n p.2)

def tied (n : ℕ) (p : Character R × Character R) : Prop :=
  0 < pairLevel D n p ∧ pairLevel D n p ≤ n ∧
    cappedLevel D n p.1 = cappedLevel D n p.2

def unique (n : ℕ) (p : Character R × Character R) : Prop :=
  0 < pairLevel D n p ∧ pairLevel D n p ≤ n ∧
    cappedLevel D n p.1 ≠ cappedLevel D n p.2

noncomputable instance tiedDecidable (n : ℕ) (p : Character R × Character R) :
    Decidable (tied D n p) := by
  unfold tied
  infer_instance

noncomputable instance uniqueDecidable (n : ℕ) (p : Character R × Character R) :
    Decidable (unique D n p) := by
  unfold unique
  infer_instance

theorem pairLevel_eq_zero_iff {n : ℕ} {p : Character R × Character R} :
    pairLevel D n p = 0 ↔ p.1 1 = 1 ∨ p.2 1 = 1 := by
  rw [pairLevel, Nat.min_eq_zero_iff, cappedLevel_eq_zero_iff, cappedLevel_eq_zero_iff]

theorem pairLevel_le_cap (n : ℕ) (p : Character R × Character R) :
    pairLevel D n p ≤ n + 1 :=
  (min_le_left ..).trans (cappedLevel_le_cap D n p.1)

@[simp] theorem pairLevel_swap (n : ℕ) (p : Character R × Character R) :
    pairLevel D n p.swap = pairLevel D n p := min_comm ..

@[simp] theorem tied_swap (n : ℕ) (p : Character R × Character R) :
    tied D n p.swap ↔ tied D n p := by
  simp only [tied, pairLevel_swap, Prod.fst_swap, Prod.snd_swap, eq_comm]

def leftTerm (a : R) (f : Character R) : Character R :=
  f ∘ₗ LinearMap.mulLeft (ZMod 2) a

@[simp] theorem leftTerm_apply (a : R) (f : Character R) (x : R) :
    leftTerm a f x = f (a * x) := rfl

def shear (a : R) (p : Character R × Character R) : Character R × Character R :=
  (p.1, p.2 + leftTerm a p.1)

def orientedShear (b : Bool) (a : R) (p : Character R × Character R) :
    Character R × Character R :=
  if b then (shear a p.swap).swap else shear a p

@[simp] theorem shear_shear (a : R) (p : Character R × Character R) :
    shear a (shear a p) = p := by
  refine Prod.ext rfl ?_
  change p.2 + leftTerm a p.1 + leftTerm a p.1 = p.2
  ext x
  simp only [LinearMap.add_apply]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

@[simp] theorem orientedShear_involutive (b : Bool) (a : R)
    (p : Character R × Character R) :
    orientedShear b a (orientedShear b a p) = p := by
  cases b <;> simp [orientedShear]

theorem shear_congr_on_words {n : ℕ} {p q : Character R × Character R}
    (a : D) (h₁ : ∀ w : List D, w.length ≤ n + 1 →
      p.1 (wordValue w) = q.1 (wordValue w))
    (h₂ : ∀ w : List D, w.length ≤ n + 1 →
      p.2 (wordValue w) = q.2 (wordValue w))
    (w : List D) (hw : w.length ≤ n) :
    (shear (a : R) p).1 (wordValue w) = (shear (a : R) q).1 (wordValue w) ∧
      (shear (a : R) p).2 (wordValue w) = (shear (a : R) q).2 (wordValue w) := by
  refine ⟨h₁ w (by omega), ?_⟩
  have hc := h₁ (a :: w) (by simpa using (Nat.succ_le_succ hw))
  simp only [wordValue_cons] at hc
  change p.2 (wordValue w) + p.1 ((a : R) * wordValue w) =
      q.2 (wordValue w) + q.1 ((a : R) * wordValue w)
  rw [h₂ w (by omega), hc]

theorem orientedShear_congr_on_words {n : ℕ} {p q : Character R × Character R}
    (b : Bool) (a : D) (h₁ : ∀ w : List D, w.length ≤ n + 1 →
      p.1 (wordValue w) = q.1 (wordValue w))
    (h₂ : ∀ w : List D, w.length ≤ n + 1 →
      p.2 (wordValue w) = q.2 (wordValue w))
    (w : List D) (hw : w.length ≤ n) :
    (orientedShear b (a : R) p).1 (wordValue w) =
        (orientedShear b (a : R) q).1 (wordValue w) ∧
      (orientedShear b (a : R) p).2 (wordValue w) =
        (orientedShear b (a : R) q).2 (wordValue w) := by
  cases b
  · exact shear_congr_on_words D a h₁ h₂ w hw
  · exact (shear_congr_on_words D (p := p.swap) (q := q.swap) a h₂ h₁ w hw).symm

def probe (f : Character R) (z : R) : D →ₗ[ZMod 2] ZMod 2 :=
  f ∘ₗ LinearMap.mulRight (ZMod 2) z ∘ₗ D.subtype

@[simp] theorem probe_apply (f : Character R) (z : R) (a : D) :
    probe D f z a = f ((a : R) * z) := rfl

/-- The nonzero probe has exactly half of its values equal to one. -/
theorem sum_ones_eq_half [Fintype D] (l : D →ₗ[ZMod 2] ZMod 2)
    {a₀ : D} (h₀ : l a₀ = 1) :
    2 * (∑ a : D, if l a = 1 then (1 : ℝ) else 0) = Fintype.card D := by
  have h₁ : (∑ a : D, if l a = 1 then (1 : ℝ) else 0) =
      ∑ a : D, if l a = 1 then (0 : ℝ) else 1 := by
    apply Fintype.sum_equiv (Equiv.addRight a₀)
    intro a
    change (if l a = 1 then (1 : ℝ) else 0) = if l (a + a₀) = 1 then 0 else 1
    rw [map_add, h₀]
    rcases eq_zero_or_one (l a) with h | h
    · simp [h]
    · rw [h, CharTwo.add_self_eq_zero]
      simp
  have h₂ : (∑ a : D, ((if l a = 1 then (1 : ℝ) else 0) +
      (if l a = 1 then (0 : ℝ) else 1))) = Fintype.card D := by
    simp only [show ∀ a : D, (if l a = 1 then (1 : ℝ) else 0) +
      (if l a = 1 then (0 : ℝ) else 1) = 1 from by intro a; split <;> simp]
    simp
  rw [Finset.sum_add_distrib, ← h₁] at h₂
  linarith

theorem sum_ones_le_half [Fintype D] (l : D →ₗ[ZMod 2] ZMod 2) :
    2 * (∑ a : D, if l a = 1 then (1 : ℝ) else 0) ≤ Fintype.card D := by
  by_cases h : ∃ a : D, l a = 1
  · obtain ⟨a,ha⟩ := h
    exact (sum_ones_eq_half D l ha).le
  · push Not at h
    simp [h]

noncomputable def score (u v : ℕ) : ℝ :=
  if v < u then 1 else if u < v then -1 else 0

theorem score_ge_neg_one (u v : ℕ) : -1 ≤ score u v := by
  unfold score
  split
  · norm_num
  · split <;> norm_num

theorem score_nonneg_of_le {u v : ℕ} (h : v ≤ u) : 0 ≤ score u v := by
  rcases h.lt_or_eq with h | h
  · simp [score, h]
  · simp [score, h]

theorem score_swap (u v : ℕ) : score v u = -score u v := by
  rcases lt_trichotomy u v with h | h | h
  · simp [score, h, not_lt.mpr h.le]
  · simp [score, h]
  · simp [score, h, not_lt.mpr h.le]

noncomputable def orientationScore (n : ℕ) (b : Bool) (a : R)
    (p : Character R × Character R) : ℝ :=
  score (pairLevel D n p) (pairLevel D n (orientedShear b a p))

theorem orientationScore_shear (n : ℕ) (b : Bool) (a : R)
    (p : Character R × Character R) :
    orientationScore D n b a (orientedShear b a p) = -orientationScore D n b a p := by
  simp only [orientationScore, orientedShear_involutive]
  exact score_swap ..

theorem orientationScore_false_swap (n : ℕ) (a : R) (p : Character R × Character R) :
    orientationScore D n false a p.swap = orientationScore D n true a p := by
  simp [orientationScore, orientedShear]

theorem source_no_increase (n : ℕ) (a : R) (p : Character R × Character R)
    (hs : cappedLevel D n p.1 = pairLevel D n p) :
    pairLevel D n (shear a p) ≤ pairLevel D n p := by
  rw [← hs, pairLevel]
  exact min_le_left ..

theorem source_half_step {n : ℕ} {p : Character R × Character R} {h : ℕ}
    (hh : pairLevel D n p = h) (hh₀ : 0 < h) (hhn : h ≤ n)
    (hs : cappedLevel D n p.1 = h) :
    ∃ z : List D, (∃ a₀ : D, probe D p.1 (wordValue z) a₀ = 1) ∧
      ∀ a : D, probe D p.1 (wordValue z) a = 1 →
        cappedLevel D n (shear (a : R) p).2 = h - 1 := by
  have hp : cappedLevel D n p.1 ≤ n := hs ▸ hhn
  obtain ⟨w, hw, hval⟩ := cappedLevel_witness D hp
  cases w with
  | nil => simp at hw; omega
  | cons a₀ z =>
    refine ⟨z, ⟨a₀, by simpa only [probe_apply, wordValue_cons] using hval⟩, ?_⟩
    intro a ha
    have hl : z.length + 1 = h := by simpa [hs] using hw
    have hlt : z.length < cappedLevel D n p.2 := by
      have hb : pairLevel D n p ≤ cappedLevel D n p.2 := min_le_right ..
      omega
    have hx : (shear (a : R) p).2 (wordValue z) = 1 := by
      change p.2 (wordValue z) + p.1 ((a : R) * wordValue z) = 1
      rw [zero_below D z hlt, zero_add]
      exact ha
    have hle := cappedLevel_le_of_word D (n := n) (f := (shear (a : R) p).2) z (by omega) hx
    have hge : z.length ≤ cappedLevel D n (shear (a : R) p).2 := by
      apply le_cappedLevel_of_zero D (by omega)
      intro u hu
      have hlt₂ : u.length < cappedLevel D n p.2 := lt_trans hu hlt
      have hlt₁ : (a :: u).length < cappedLevel D n p.1 := by simp; omega
      have hz := zero_below D (a :: u) hlt₁
      change p.2 (wordValue u) + p.1 (wordValue (a :: u)) = 0
      rw [zero_below D u hlt₂, hz, zero_add]
    omega

theorem target_cancellation {n : ℕ} {p : Character R × Character R}
    (hn : pairLevel D n p ≤ n)
    (ht : cappedLevel D n p.2 = pairLevel D n p) :
    ∃ w : List D, ∀ a : D,
      pairLevel D n p < pairLevel D n (shear (a : R) p) →
        probe D p.1 (wordValue w) a = 1 := by
  have hp : cappedLevel D n p.2 ≤ n := ht ▸ hn
  obtain ⟨w, hw, hv⟩ := cappedLevel_witness D hp
  refine ⟨w, ?_⟩
  intro a ha
  have hb : pairLevel D n (shear (a : R) p) ≤
      cappedLevel D n (shear (a : R) p).2 := min_le_right ..
  have hz := zero_below D (n := n) (f := (shear (a : R) p).2) w (by omega)
  change p.2 (wordValue w) + probe D p.1 (wordValue w) a = 0 at hz
  rw [hv] at hz
  rcases eq_zero_or_one (probe D p.1 (wordValue w) a) with h | h
  · rw [h, add_zero] at hz
    exact (one_ne_zero hz).elim
  · exact h

/-- Coefficient one duplicates the minimum level from the source, without changing it. -/
theorem coefficient_one_tie {n : ℕ} {p : Character R × Character R}
    (hpos : 0 < pairLevel D n p) (hn : pairLevel D n p ≤ n)
    (hu : cappedLevel D n p.1 < cappedLevel D n p.2) :
    tied D n (shear 1 p) := by
  have hs : pairLevel D n p = cappedLevel D n p.1 := min_eq_left hu.le
  obtain ⟨w, hw, hv⟩ := cappedLevel_witness D (f := p.1) (n := n) (by omega)
  have hle : cappedLevel D n (shear (1 : R) p).2 ≤ cappedLevel D n p.1 := by
    rw [← hw]
    apply cappedLevel_le_of_word D w (by omega)
    change p.2 (wordValue w) + p.1 (1 * wordValue w) = 1
    rw [one_mul, zero_below D (n := n) w (by omega), zero_add, hv]
  have hge : cappedLevel D n p.1 ≤ cappedLevel D n (shear (1 : R) p).2 := by
    apply le_cappedLevel_of_zero D (cappedLevel_le_cap D n p.1)
    intro u hul
    change p.2 (wordValue u) + p.1 (1 * wordValue u) = 0
    rw [one_mul, zero_below D u (hul.trans hu), zero_below D u hul, zero_add]
  have he : cappedLevel D n (shear (1 : R) p).2 = cappedLevel D n p.1 := le_antisymm hle hge
  have hf : pairLevel D n (shear (1 : R) p) = pairLevel D n p := by
    rw [hs]
    change min (cappedLevel D n p.1) (cappedLevel D n (shear (1 : R) p).2) = _
    rw [he, min_self]
  exact ⟨hf ▸ hpos, hf ▸ hn, he.symm⟩

theorem pairLevel_congr {n : ℕ} {p q : Character R × Character R}
    (h₁ : ∀ w : List D, w.length ≤ n → p.1 (wordValue w) = q.1 (wordValue w))
    (h₂ : ∀ w : List D, w.length ≤ n → p.2 (wordValue w) = q.2 (wordValue w)) :
    pairLevel D n p = pairLevel D n q := by
  rw [pairLevel, pairLevel, cappedLevel_congr D h₁, cappedLevel_congr D h₂]

theorem tied_congr {n : ℕ} {p q : Character R × Character R}
    (h₁ : ∀ w : List D, w.length ≤ n → p.1 (wordValue w) = q.1 (wordValue w))
    (h₂ : ∀ w : List D, w.length ≤ n → p.2 (wordValue w) = q.2 (wordValue w)) :
    tied D n p ↔ tied D n q := by
  rw [tied, tied, pairLevel_congr D h₁ h₂, cappedLevel_congr D h₁, cappedLevel_congr D h₂]

theorem orientationScore_congr {n : ℕ} {p q : Character R × Character R}
    (b : Bool) (a : D) (h₁ : ∀ w : List D, w.length ≤ n + 1 →
      p.1 (wordValue w) = q.1 (wordValue w))
    (h₂ : ∀ w : List D, w.length ≤ n + 1 →
      p.2 (wordValue w) = q.2 (wordValue w)) :
    orientationScore D n b (a : R) p = orientationScore D n b (a : R) q := by
  unfold orientationScore
  rw [pairLevel_congr D (fun w hw => h₁ w (by omega)) (fun w hw => h₂ w (by omega))]
  rw [pairLevel_congr D
    (fun w hw => (orientedShear_congr_on_words D b a h₁ h₂ w hw).1)
    (fun w hw => (orientedShear_congr_on_words D b a h₁ h₂ w hw).2)]

theorem source_strict_decrease_half [Fintype D] {n : ℕ} {p : Character R × Character R}
    (hh₀ : 0 < pairLevel D n p) (hhn : pairLevel D n p ≤ n)
    (hs : cappedLevel D n p.1 = pairLevel D n p) :
    (Fintype.card D : ℝ) / 2 ≤ ∑ a : D,
      if pairLevel D n (shear (a : R) p) < pairLevel D n p then (1 : ℝ) else 0 := by
  obtain ⟨z, ⟨a₀, ha₀⟩, hstep⟩ := source_half_step D rfl hh₀ hhn hs
  have hbal := sum_ones_eq_half D _ ha₀
  have hg : (∑ a : D, if probe D p.1 (wordValue z) a = 1 then (1 : ℝ) else 0) ≤
        ∑ a : D, if pairLevel D n (shear (a : R) p) < pairLevel D n p then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : probe D p.1 (wordValue z) a = 1
    · have hdec : pairLevel D n (shear (a : R) p) < pairLevel D n p := by
        apply (show pairLevel D n (shear (a : R) p) ≤
          cappedLevel D n (shear (a : R) p).2 from min_le_right ..).trans_lt
        rw [hstep a ha]
        omega
      simp [ha, hdec]
    · rw [ite_eq_right ha]
      split <;> norm_num
  linarith

theorem target_strict_increase_le_half [Fintype D] {n : ℕ} {p : Character R × Character R}
    (hhn : pairLevel D n p ≤ n)
    (ht : cappedLevel D n p.2 = pairLevel D n p) :
    (∑ a : D, if pairLevel D n p < pairLevel D n (shear (a : R) p) then (1 : ℝ) else 0) ≤
      (Fintype.card D : ℝ) / 2 := by
  obtain ⟨w, hw⟩ := target_cancellation D hhn ht
  have hb := sum_ones_le_half D (probe D p.1 (wordValue w))
  have hg : (∑ a : D,
        if pairLevel D n p < pairLevel D n (shear (a : R) p) then (1 : ℝ) else 0) ≤
        ∑ a : D, if probe D p.1 (wordValue w) a = 1 then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro a _
    split
    · rename_i h
      simp [hw a h]
    · split <;> norm_num
  linarith

theorem source_sum [Fintype D] {n : ℕ} {p : Character R × Character R}
    (hh₀ : 0 < pairLevel D n p) (hhn : pairLevel D n p ≤ n)
    (hs : cappedLevel D n p.1 = pairLevel D n p) :
    (Fintype.card D : ℝ) / 2 ≤
      ∑ a : D, orientationScore D n false (a : R) p := by
  apply (source_strict_decrease_half D hh₀ hhn hs).trans
  apply Finset.sum_le_sum
  intro a _
  change (if pairLevel D n (shear (a : R) p) < pairLevel D n p then (1 : ℝ) else 0) ≤
    score (pairLevel D n p) (pairLevel D n (shear (a : R) p))
  split
  · rename_i hdec
    simp [score, hdec]
  · exact score_nonneg_of_le (source_no_increase D n (a : R) p hs)

theorem target_sum [Fintype D] {n : ℕ} {p : Character R × Character R}
    (hhn : pairLevel D n p ≤ n)
    (ht : cappedLevel D n p.2 = pairLevel D n p) :
    -(Fintype.card D : ℝ) / 2 ≤
      ∑ a : D, orientationScore D n false (a : R) p := by
  have hb := target_strict_increase_le_half D hhn ht
  have hg : (∑ a : D,
        -(if pairLevel D n p < pairLevel D n (shear (a : R) p) then (1 : ℝ) else 0)) ≤
      ∑ a : D, orientationScore D n false (a : R) p := by
    apply Finset.sum_le_sum
    intro a _
    change -(if pairLevel D n p < pairLevel D n (shear (a : R) p) then (1 : ℝ) else 0) ≤
      score (pairLevel D n p) (pairLevel D n (shear (a : R) p))
    split
    · exact score_ge_neg_one ..
    · rename_i h
      rw [neg_zero]
      exact score_nonneg_of_le (not_lt.mp h)
  rw [Finset.sum_neg_distrib] at hg
  linarith

noncomputable def averagedScore [Fintype D] (n : ℕ)
    (p : Character R × Character R) : ℝ :=
  ((∑ a : D, orientationScore D n false (a : R) p) +
    (∑ a : D, orientationScore D n true (a : R) p)) / (2 * Fintype.card D)

theorem averagedScore_ge_neg_one [Fintype D] (n : ℕ)
    (p : Character R × Character R) : -1 ≤ averagedScore D n p := by
  have hp : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  rw [averagedScore, le_div_iff₀ (by positivity)]
  have hs (b : Bool) : (∑ _a : D, (-1 : ℝ)) ≤
      ∑ a : D, orientationScore D n b (a : R) p :=
    Finset.sum_le_sum (fun _ _ => score_ge_neg_one ..)
  have hf := hs false
  have ht := hs true
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hf ht
  linarith

theorem averagedScore_pos_level [Fintype D] {n : ℕ} {p : Character R × Character R}
    (h₀ : 0 < pairLevel D n p) (hn : pairLevel D n p ≤ n) :
    (if tied D n p then (1/2 : ℝ) else 0) ≤ averagedScore D n p := by
  classical
  have hp : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  rw [averagedScore, le_div_iff₀ (by positivity)]
  rcases lt_trichotomy (cappedLevel D n p.1) (cappedLevel D n p.2) with h | h | h
  · have htie : ¬tied D n p := fun ht => h.ne ht.2.2
    rw [ite_eq_right htie]
    have hfs := source_sum D h₀ hn (min_eq_left h.le).symm
    have hts := target_sum D (p := p.swap)
      (by simpa using hn) (by simpa only [Prod.snd_swap, pairLevel_swap] using
        (show cappedLevel D n p.1 = pairLevel D n p from (min_eq_left h.le).symm))
    simp only [orientationScore_false_swap] at hts
    linarith
  · rw [ite_eq_left (show tied D n p from ⟨h₀, hn, h⟩)]
    have hfs := source_sum D h₀ hn (min_eq_left h.le).symm
    have hts := source_sum D (p := p.swap) (by simpa using h₀)
      (by simpa using hn) (by simpa only [Prod.fst_swap, pairLevel_swap] using
        (show cappedLevel D n p.2 = pairLevel D n p from (min_eq_right h.ge).symm))
    simp only [orientationScore_false_swap] at hts
    linarith
  · have htie : ¬tied D n p := fun ht => h.ne ht.2.2.symm
    rw [ite_eq_right htie]
    have hfs := target_sum D hn (min_eq_right h.le).symm
    have hts := source_sum D (p := p.swap) (by simpa using h₀)
      (by simpa using hn) (by simpa only [Prod.fst_swap, pairLevel_swap] using
        (show cappedLevel D n p.2 = pairLevel D n p from (min_eq_right h.le).symm))
    simp only [orientationScore_false_swap] at hts
    linarith

/-- The cap makes the tail contribute nonnegatively, even before the tail
mass is known to vanish. -/
theorem averagedScore_bound [Fintype D] (n : ℕ) (p : Character R × Character R) :
    (if tied D n p then (1/2 : ℝ) else 0) -
      (if pairLevel D n p = 0 then 1 else 0) ≤ averagedScore D n p := by
  classical
  by_cases h₀ : pairLevel D n p = 0
  · have ht : ¬tied D n p := fun h => (ne_of_gt h.1) h₀
    simp only [ht, ite_false, h₀, ite_true, zero_sub]
    exact averagedScore_ge_neg_one D n p
  · rw [ite_eq_right h₀, sub_zero]
    by_cases hn : pairLevel D n p ≤ n
    · exact averagedScore_pos_level D (by omega) hn
    · have ht : ¬tied D n p := fun h => hn h.2.1
      rw [ite_eq_right ht, averagedScore]
      apply div_nonneg _ (by positivity)
      have h (b : Bool) : 0 ≤ ∑ a : D, orientationScore D n b (a : R) p := by
        apply Finset.sum_nonneg
        intro a _
        apply score_nonneg_of_le
        have hcap := pairLevel_le_cap D n (orientedShear b (a : R) p)
        omega
      exact add_nonneg (h false) (h true)

/-- At least one unit shear turns a unique positive minimum into a tie. -/
theorem coefficient_one_tie_average (n : ℕ) (p : Character R × Character R) :
    (if unique D n p then (1/2 : ℝ) else 0) ≤
      ((if tied D n (orientedShear false 1 p) then 1 else 0) +
        (if tied D n (orientedShear true 1 p) then 1 else 0)) / 2 := by
  classical
  by_cases hu : unique D n p
  · rw [ite_eq_left hu]
    rcases lt_or_gt_of_ne hu.2.2 with h | h
    · have hp : tied D n (orientedShear false 1 p) :=
        coefficient_one_tie D hu.1 hu.2.1 h
      rw [ite_eq_left hp]
      split <;> norm_num
    · have hp : tied D n (orientedShear true 1 p) := by
        change tied D n (shear 1 p.swap).swap
        rw [tied_swap]
        apply coefficient_one_tie D (p := p.swap)
        · simpa using hu.1
        · simpa using hu.2.1
        · exact h
      rw [ite_eq_left hp]
      split <;> norm_num
  · rw [ite_eq_right hu]
    split <;> split <;> norm_num

theorem tied_unique_partition (n : ℕ) (p : Character R × Character R) :
    ((if pairLevel D n p = 0 then (1 : ℝ) else 0) +
      (if tied D n p then 1 else 0) +
      (if unique D n p then 1 else 0) +
      (if pairLevel D n p = n + 1 then 1 else 0)) = 1 := by
  have hcap := pairLevel_le_cap D n p
  by_cases h₀ : pairLevel D n p = 0
  · have ht : ¬tied D n p := fun ht => (ne_of_gt ht.1) h₀
    have hu : ¬unique D n p := fun hu => (ne_of_gt hu.1) h₀
    simp [h₀, ht, hu]
  by_cases hn : pairLevel D n p ≤ n
  · have he : pairLevel D n p ≠ n + 1 := by omega
    have hp : 0 < pairLevel D n p := by omega
    simp [tied, unique, h₀, hn, he, hp]
    split <;> simp_all
  · have ht : ¬tied D n p := fun ht => hn ht.2.1
    have hu : ¬unique D n p := fun hu => hn hu.2.1
    have he : pairLevel D n p = n + 1 := by omega
    simp [ht, hu, he]

end HaltingLCS.SpectralRoots.LinearShearDegrees
