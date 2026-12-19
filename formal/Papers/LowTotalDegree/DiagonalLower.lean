module

public import Papers.LowTotalDegree.EndToEnd
import Mathlib.Tactic

/-! The point-prediction obstruction for the diagonal test. -/

@[expose] public section

namespace Papers.LowTotalDegree.DiagonalLower

open Finset MvPolynomial EndToEnd

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

/-- The last-coordinate function of one higher degree used in the hard strategy. -/
def hard (j : Fin m) (d : ℕ) (x : Fin m → F) : F := x j ^ (d + 1)

omit [Fintype F] [DecidableEq F] in
/-- On directions fixing the last coordinate the hard function is constant. -/
theorem hard_along_fixed (j : Fin m) (a v : Fin m → F) (hv : v j = 0) (t : F) :
    hard j d (a + t • v) = hard j d a := by
  simp [hard, Pi.add_apply, Pi.smul_apply, hv]

/-- Every legal global word has agreement at most (d+1)/q with the hard point answers. -/
theorem hard_agreement (j : Fin m) {w : (Fin m → F) → F} (hw : w ∈ EndToEnd.code F m d) :
    ((univ.filter fun x => w x = hard j d x).card : ℝ) /
      (Fintype.card F : ℝ) ^ m ≤ (d + 1 : ℝ) / Fintype.card F := by
  classical
  obtain ⟨P, hP, hp⟩ := (mem_filter.mp hw).2
  let Q : MvPolynomial (Fin m) F := X j ^ (d + 1)
  have hQ : Q.totalDegree = d + 1 := by
    exact totalDegree_X_pow j (d + 1)
  have hne : P - Q ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [h, hQ] at hP
    omega)
  have hdeg : (P - Q).totalDegree ≤ d + 1 :=
    (totalDegree_sub _ _).trans (max_le (hP.trans (Nat.le_succ d)) hQ.le)
  have hroot := root_fraction_le hne
  have he (x : Fin m → F) :
      eval x (P - Q) = 0 ↔ w x = hard j d x := by
    simp [hp, Q, hard, sub_eq_zero]
  simpa only [he] using hroot.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hdeg) (by positivity))

/-- The hard branch has prediction error at least 3/4, even for a randomized word. -/
theorem hard_mismatch (j : Fin m) {w : (Fin m → F) → F} (hw : w ∈ EndToEnd.code F m d)
    (hq : 4 * (d + 1) ≤ Fintype.card F) :
    (3 / 4 : ℝ) ≤ ((univ.filter fun x => w x ≠ hard j d x).card : ℝ) /
      (Fintype.card F : ℝ) ^ m := by
  have h1 := hard_agreement j hw
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hq' : (4 : ℝ) * (d + 1) ≤ Fintype.card F := by exact_mod_cast hq
  have ht : ((univ.filter fun x => w x = hard j d x).card : ℝ) +
      ((univ.filter fun x => w x ≠ hard j d x).card : ℝ) = (Fintype.card F : ℝ) ^ m := by
    have hn := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m → F)))
      (fun x => w x = hard j d x)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hn
    exact_mod_cast hn
  have hrat : (d + 1 : ℝ) / Fintype.card F ≤ 1 / 4 := by
    rw [div_le_iff₀ hq0]
    linarith
  have hsum := congrArg (fun y : ℝ => y / (Fintype.card F : ℝ) ^ m) ht
  rw [add_div, div_self (by positivity)] at hsum
  linarith [h1.trans hrat]

end Papers.LowTotalDegree.DiagonalLower
