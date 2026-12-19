module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Polynomial facts used by the line test

Source: `tensor-stability.tex`, Section 1 ("Sharpness and zero error") and Section 2
("Specialization to lines", "Root bound used here and below").

## Main results

* `root_fraction_le` — a nonzero polynomial of total degree `d` on `𝔽_q^m` vanishes on a
  fraction at most `d/q` (the root bound; via Mathlib's Schwartz–Zippel lemma).
* `natDegree_restrictLine_le` — the restriction of `P` to an affine line `t ↦ a + t v` is a
  univariate polynomial of degree at most `totalDegree P`.
* `card_agree_le` — two distinct univariate polynomials of degree `≤ d` agree at most `d` times.
* `chi_le_half` — `χ = d/(q-1) ≤ 1/2` when `q ≥ 2d + 1`.
* `zero_is_best_predictor` — the sharpness example of Section 1: if Bob answers `1` on a fraction
  `δ < 1/4` of the points and `0` elsewhere, every nonzero polynomial of total degree `≤ d`
  (`2d ≤ q`) errs strictly more often than the zero polynomial.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Finset MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Root bound.** A nonzero polynomial of total degree at most `d` on `𝔽_q^m` vanishes on a
fraction at most `d/q` of the points. -/
theorem root_fraction_le {m : ℕ} {p : MvPolynomial (Fin m) F} (hp : p ≠ 0) :
    ((univ.filter fun x : Fin m → F => eval x p = 0).card : ℝ) / (Fintype.card F : ℝ) ^ m ≤
      p.totalDegree / Fintype.card F := by
  have h := schwartz_zippel_totalDegree hp (univ : Finset F)
  rw [Fintype.piFinset_univ, card_univ] at h
  have h' := (NNRat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

/-- The restriction of `P` to the affine line `t ↦ a + t v`, as a univariate polynomial. -/
noncomputable def restrictLine {m : ℕ} (P : MvPolynomial (Fin m) F) (a v : Fin m → F) :
    Polynomial F :=
  aeval (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P

omit [Fintype F] [DecidableEq F] in
lemma eval_restrictLine {m : ℕ} (P : MvPolynomial (Fin m) F) (a v : Fin m → F) (t : F) :
    (restrictLine P a v).eval t = eval (fun i => a i + t * v i) P := by
  unfold restrictLine
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

omit [Fintype F] [DecidableEq F] in
/-- A polynomial of total degree `d` restricts to a univariate polynomial of degree at most `d` on
every affine line. -/
theorem natDegree_restrictLine_le {m : ℕ} (P : MvPolynomial (Fin m) F) (a v : Fin m → F) :
    (restrictLine P a v).natDegree ≤ P.totalDegree := by
  unfold restrictLine
  rw [aeval_def, eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (((Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) ^ s i)).natDegree
      ≤ ∑ i, s i := by
        refine Finset.sum_le_sum fun i _ => (Polynomial.natDegree_pow_le).trans ?_
        have h1 : (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 :=
          add_comm (Polynomial.C (a i)) _ ▸ Polynomial.natDegree_linear_le
        calc s i * _ ≤ s i * 1 := Nat.mul_le_mul_left _ h1
          _ = s i := mul_one _
    _ = s.sum fun _ e => e := by
        rw [Finsupp.sum_fintype]; simp
    _ ≤ P.totalDegree := le_totalDegree hs

/-- Two distinct univariate polynomials of degree at most `d` agree at most `d` times. -/
theorem card_agree_le {d : ℕ} {f g : Polynomial F} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (hfg : f ≠ g) : (univ.filter fun x => f.eval x = g.eval x).card ≤ d := by
  have hne : f - g ≠ 0 := sub_ne_zero.mpr hfg
  calc (univ.filter fun x => f.eval x = g.eval x).card
      ≤ (f - g).roots.toFinset.card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [mem_filter, mem_univ, true_and] at hx
        simp [Multiset.mem_toFinset, Polynomial.mem_roots hne, hx]
    _ ≤ (f - g).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f - g).natDegree := Polynomial.card_roots' _
    _ ≤ d := (Polynomial.natDegree_sub_le _ _).trans (max_le hf hg)

/-- `χ = d/(q - 1) ≤ 1/2` as soon as `q ≥ 2d + 1`. -/
theorem chi_le_half {d q : ℕ} (hq : 2 * d + 1 ≤ q) : (d : ℝ) / ((q : ℝ) - 1) ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hq' : (2 * d + 1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- **Sharpness of Theorem 1.1** (`tensor-stability.tex`, Section 1). Let Bob's answer `f` be
nonzero on a fraction `δ < 1/4` of the points and let `2d ≤ q`. Every nonzero polynomial `P` of
total degree at most `d` disagrees with `f` on strictly more points than the zero polynomial does,
so the best predictor is zero. -/
theorem zero_is_best_predictor {m d : ℕ} (hdq : 2 * d ≤ Fintype.card F)
    (f : (Fin m → F) → F) {δ : ℝ} (hδ : δ < 1 / 4)
    (hfδ : ((univ.filter fun x => f x ≠ 0).card : ℝ) = δ * (Fintype.card F : ℝ) ^ m)
    {P : MvPolynomial (Fin m) F} (hP : P ≠ 0) (hdeg : P.totalDegree ≤ d) :
    ((univ.filter fun x => f x ≠ 0).card : ℝ) <
      ((univ.filter fun x => eval x P ≠ f x).card : ℝ) := by
  set N : ℝ := (Fintype.card F : ℝ) ^ m with hN
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hN0 : 0 < N := by positivity
  -- roots of `P` take at most a `d/q ≤ 1/2` fraction
  have hroot := root_fraction_le hP
  have hdq' : (P.totalDegree : ℝ) / Fintype.card F ≤ 1 / 2 := by
    rw [div_le_iff₀ hq0]
    have : (P.totalDegree : ℝ) ≤ d := by exact_mod_cast hdeg
    have : (2 * d : ℝ) ≤ Fintype.card F := by exact_mod_cast hdq
    linarith
  have hzeros : ((univ.filter fun x : Fin m → F => eval x P = 0).card : ℝ) ≤ N / 2 := by
    have := hroot.trans hdq'
    rw [div_le_iff₀ hN0] at this
    linarith
  -- every point lies in `{P = 0}`, in `{f ≠ 0}`, or in `{P ≠ f}`
  have hcover : (univ : Finset (Fin m → F)) ⊆
      (univ.filter fun x => eval x P = 0) ∪ (univ.filter fun x => f x ≠ 0) ∪
        (univ.filter fun x => eval x P ≠ f x) := by
    intro x _
    by_cases h1 : eval x P = 0
    · simp [h1]
    by_cases h2 : f x = 0
    · simp [h1, h2]
    · simp [h2]
  have hcard := Finset.card_le_card hcover
  have hunion := (Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le
      (univ.filter fun x : Fin m → F => eval x P = 0) (univ.filter fun x => f x ≠ 0))
      (univ.filter fun x => eval x P ≠ f x).card)
  have htot : (N : ℝ) ≤ ((univ.filter fun x : Fin m → F => eval x P = 0).card : ℝ) +
      ((univ.filter fun x => f x ≠ 0).card : ℝ) +
        ((univ.filter fun x => eval x P ≠ f x).card : ℝ) := by
    have h := hcard.trans hunion
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    rw [hN]
    exact_mod_cast h
  rw [hfδ] at htot ⊢
  nlinarith

end Papers.LowTotalDegree
