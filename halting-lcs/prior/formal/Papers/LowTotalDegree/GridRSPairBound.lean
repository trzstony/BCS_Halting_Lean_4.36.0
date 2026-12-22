module

public import Papers.LowTotalDegree.CslibPolishchukSpielman.Agreement
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Exact arbitrary-evaluation Reed–Solomon distance and the high-agreement
square-grid consequence of the checked Polishchuk–Spielman theorem. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Polynomial Polynomial.Bivariate
open scoped Polynomial.Bivariate

variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq F]

/-- Degree at most r translates to a rank-r+1 code with at most r
agreement positions between distinct words, even for a proper evaluation subset. -/
theorem grid_rs_agreement_card (a : ι → F) (ha : Function.Injective a) (r : ℕ)
    (f g : Cslib.Code.reedSolomon a (r + 1)) (hfg : f ≠ g) :
    (univ.filter (fun i => f.val i = g.val i)).card ≤ r := by
  obtain ⟨p, hp, hpf⟩ := Cslib.Code.mem_reedSolomon.mp f.property
  obtain ⟨q, hq, hqg⟩ := Cslib.Code.mem_reedSolomon.mp g.property
  have hdeg (p : F[X]) (hp : p.degree < (↑(r + 1) : WithBot ℕ)) : p.natDegree ≤ r := by
    by_cases h : p = 0
    · simpa only [h, natDegree_zero] using Nat.zero_le r
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).2 hp)
  have hpq : p ≠ q := by
    intro he
    apply hfg
    exact Subtype.ext (hpf.symm.trans (he ▸ hqg))
  rw [← hpf, ← hqg]
  exact Cslib.Code.card_filter_eval_eq_eval_le ha (hdeg p hp) (hdeg q hq) hpq

set_option maxHeartbeats 250000 in
-- Set the integer error budget by floor square root and apply the joint distance bound.
theorem grid_ps_square_count {A B : Finset F} {n r : ℕ} {row col : F → F[X]}
    (hA : A.card = n) (hB : B.card = n)
    (hdegree : 128 * r ≤ n)
    (hrow : ∀ y ∈ B, (row y).natDegree ≤ r)
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ r)
    (herror : 16 * (rowColDisagree A B row col).card < n * n) :
    ∃ Q : F[X][Y], (swap Q).natDegree ≤ r ∧ Q.natDegree ≤ r ∧
      ((A ×ˢ B).filter fun p =>
        (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1 ∨
        (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2).card ≤
        2 * (rowColDisagree A B row col).card := by
  let E := (rowColDisagree A B row col).card
  let e := Nat.sqrt E
  change 16 * E < n * n at herror
  have hsmall : 4 * e < n := by
    by_contra! hn
    have hs := Nat.mul_le_mul hn hn
    have he := Nat.mul_le_mul_left 16 (Nat.sqrt_le E)
    change 16 * (e * e) ≤ 16 * E at he
    exact (lt_irrefl (n * n)) (calc
      n * n ≤ (4 * e) * (4 * e) := hs
      _ = 16 * (e * e) := by ring
      _ ≤ 16 * E := he
      _ < n * n := herror)
  have hn : 0 < n := by omega
  have hcond : B.card * (r + e) + A.card * (r + e) < A.card * B.card := by
    rw [hA, hB, ← mul_add]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hn
  have hE : E < (e + 1) * (e + 1) := Nat.lt_succ_sqrt E
  obtain ⟨Q, hQX, hQY, hR, hC⟩ := exists_bivariate_of_rowCol_disagree_lt hrow hcol hcond hE
  refine ⟨Q, hQX, hQY, ?_⟩
  let Bbad := ((A ×ˢ B).filter fun p =>
        (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1 ∨
        (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2).card
  have h := card_gridDisagree_mul_min_le_card_rowColDisagree hrow hcol hQX hQY hR hC
  rw [hA, hB, min_self] at h
  change Bbad * (n * (n - r - e)) ≤ n * n * E at h
  have h' : n * (Bbad * (n - r - e)) ≤ n * (n * E) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm Bbad n] using h
  have hh := Nat.le_of_mul_le_mul_left h' hn
  have hgood : n ≤ 2 * (n - r - e) := by omega
  have hb : Bbad * n ≤ (2 * E) * n := calc
    _ ≤ Bbad * (2 * (n - r - e)) := Nat.mul_le_mul_left Bbad hgood
    _ = 2 * (Bbad * (n - r - e)) := by ring
    _ ≤ 2 * (n * E) := Nat.mul_le_mul_left 2 hh
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hb hn

end Papers.LowTotalDegree.Grid
