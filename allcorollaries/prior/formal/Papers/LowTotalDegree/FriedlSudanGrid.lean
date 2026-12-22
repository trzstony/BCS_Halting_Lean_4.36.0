module

public import Papers.LowTotalDegree.FriedlSudanUnique
public import Papers.LowTotalDegree.TracialSignDecoding
public import Papers.LowTotalDegree.FSBackportReedSolomonRowsColumns
import Mathlib.Tactic

/-! Bivariate agreement for the good surfaces in the Friedl–Sudan correction. -/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanProof

open Finset Polynomial FriedlSudanSampling TracialSignDecoding
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [Field F] in
theorem avg_errors (f g : F → F) :
    avg (fun t => mismatch (f t) (g t)) = (errors f g : ℝ) / Fintype.card F := by
  classical
  unfold avg errors mismatch
  congr 1
  have he (x : F) : (if f x = g x then (0 : ℝ) else 1) =
      if f x ≠ g x then 1 else 0 := by by_cases h : f x = g x <;> simp [h]
  simp only [he, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma avg_indicator {A : Type*} [Fintype A] (p : A → Prop)
    [DecidablePred p] :
    avg (fun a => if p a then (1 : ℝ) else 0) =
      ((univ.filter p).card : ℝ) / Fintype.card A := by
  unfold avg
  simp only [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma avg_grid_disagreements (rows cols : F → F[X]) (tab : F → F → F)
    (hr : avg (fun a => avg (fun b => mismatch ((rows a).eval b) (tab a b))) < 1 / 16)
    (hc : avg (fun b => avg (fun a => mismatch ((cols b).eval a) (tab a b))) < 1 / 16) :
    8 * (((univ : Finset F) ×ˢ (univ : Finset F)).filter
      (fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2)).card <
        Fintype.card F ^ 2 := by
  classical
  let G := fun z : F × F => mismatch ((rows z.2).eval z.1) (tab z.2 z.1)
  let H := fun z : F × F => mismatch ((cols z.1).eval z.2) (tab z.2 z.1)
  have hg : avg G < 1 / 16 := by
    rw [← avg_equiv (Equiv.prodComm F F) G, avg_prod]
    exact hr
  have hh : avg H < 1 / 16 := by
    rw [avg_prod]
    exact hc
  have hle : avg (fun z : F × F => mismatch ((rows z.2).eval z.1) ((cols z.1).eval z.2)) ≤
      avg G + avg H := by
    rw [← avg_add]
    refine avg_mono fun z => ?_
    exact (mismatch_triangle ((rows z.2).eval z.1) (tab z.2 z.1) ((cols z.1).eval z.2)).trans_eq
      (by rw [mismatch_symm (tab z.2 z.1)])
  let n := (((univ : Finset F) ×ˢ (univ : Finset F)).filter
      (fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2)).card
  have hn : avg (fun z : F × F => mismatch ((rows z.2).eval z.1) ((cols z.1).eval z.2)) =
      (n : ℝ) / (Fintype.card F : ℝ) ^ 2 := by
    have he (z : F × F) : mismatch ((rows z.2).eval z.1) ((cols z.1).eval z.2) =
        if (rows z.2).eval z.1 ≠ (cols z.1).eval z.2 then 1 else 0 := by
      unfold mismatch
      split_ifs <;> simp_all
    simp only [he, avg_indicator, Fintype.card_prod, Nat.cast_mul, n, univ_product_univ, pow_two]
  rw [hn] at hle
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2 := by positivity
  have hx := (div_lt_iff₀ hpos).mp (show (n : ℝ) / (Fintype.card F : ℝ) ^ 2 < 1 / 8 by linarith)
  change 8 * n < Fintype.card F ^ 2
  exact_mod_cast (show 8 * (n : ℝ) < (Fintype.card F : ℝ) ^ 2 by linarith)

set_option maxHeartbeats 450000 in
-- Finite grid counting and mixed natural/real degree inequalities elaborate together.
/-- A grid with two families below one sixteenth error has one common bivariate fit
matching at least three fifths of its whole row and column polynomials. -/
theorem good_grid_fit (rows cols : F → F[X]) (tab : F → F → F)
    (hd : 3200 * (d + 1) ≤ Fintype.card F)
    (hrow : ∀ a, (rows a).natDegree ≤ d) (hcol : ∀ b, (cols b).natDegree ≤ d)
    (hr : avg (fun a => avg (fun b => mismatch ((rows a).eval b) (tab a b))) < 1 / 16)
    (hc : avg (fun b => avg (fun a => mismatch ((cols b).eval a) (tab a b))) < 1 / 16) :
    ∃ Q : F[X][Y], (∀ j, (Q.coeff j).degree < ↑(d + 1)) ∧ Q.degree < ↑(d + 1) ∧
      Fintype.card F - (2 * Fintype.card F / 5 - 1) ≤
        (univ.filter fun y => Q.eval (C y) = rows y).card ∧
      Fintype.card F - (2 * Fintype.card F / 5 - 1) ≤
        (univ.filter fun x => Q.map (evalRingHom x) = cols x).card := by
  classical
  let q := Fintype.card F
  let e := 2 * q / 5
  have hh := avg_grid_disagreements rows cols tab hr hc
  let n := (((univ : Finset F) ×ˢ (univ : Finset F)).filter
      (fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2)).card
  have hn : 8 * n < q ^ 2 := hh
  have he : 3 * q ≤ 8 * e := by omega
  have he8 : q ^ 2 < 8 * e * e := by
    have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
    have h : 3 * (q : ℝ) ≤ 8 * (e : ℝ) := by exact_mod_cast he
    have he0 : (0 : ℝ) ≤ e := by positivity
    have ht := mul_le_mul h h (by positivity) (by positivity)
    exact_mod_cast (show (q : ℝ) ^ 2 < 8 * (e : ℝ) * (e : ℝ) by
      nlinarith [sq_pos_of_pos hq])
  have hne : n < e * e := Nat.lt_of_mul_lt_mul_left
    (hn.trans (by simpa only [Nat.mul_assoc] using he8))
  have hside : 2 * (e + d) < q := by omega
  have hsize : (e + (d + 1) - 1) * q + (e + (d + 1) - 1) * q < q * q := by
    rw [show e + (d + 1) - 1 = e + d by omega, ← Nat.add_mul, ← two_mul]
    exact Nat.mul_lt_mul_of_pos_right hside (by exact Fintype.card_pos (α := F))
  have hdeg (p : F[X]) (h : p.natDegree ≤ d) : p.degree < ↑(d + 1) :=
    degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le h))
  exact Cslib.PCP.exists_bivariate_agree_on_grid_slices univ univ rows cols
    (Nat.succ_pos _) (Nat.succ_pos _) (fun y _ => hdeg _ (hrow y)) (fun x _ => hdeg _ (hcol x))
    (by simpa only [card_univ] using hsize) hne

end Papers.LowTotalDegree.FriedlSudanProof
