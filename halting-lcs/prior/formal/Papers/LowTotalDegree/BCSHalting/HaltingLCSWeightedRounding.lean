module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSSignedRounding
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedCut
import Mathlib.Tactic

/-! The three-slot product and commutator words of a row. The count of
five occurrences per slot gives the manuscript's constant twenty-five. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedRounding

open Matrix Finset Unitary Papers.LowTotalDegree.Dilation
open BaseRestrictionGap HaltingConjugacyWords BaseSchmidtMismatch BaseWeightedRelators
open BaseCutIsometry BaseSpectralCutEstimate SlofstraSixRows HaltingLCSSignedRounding
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

variable {V I n : Type} [Fintype I] [Fintype n] [DecidableEq n]

def rowWord (v : Fin 3 → V) (r : Fin 4) : List V :=
  ![[v 0, v 1, v 2],
    [v 0, v 1, v 0, v 1],
    [v 0, v 2, v 0, v 2],
    [v 1, v 2, v 1, v 2]] r

def rowSign (b : Bool) (r : Fin 4) : Bool := if r = 0 then b else false

omit [Fintype I] [Fintype n] [DecidableEq n] in
theorem rowWord_length (v : Fin 3 → V) (r : Fin 4) : (rowWord v r).length ≤ 4 := by
  fin_cases r <;> simp [rowWord]

omit [Fintype I] [Fintype n] [DecidableEq n] in
theorem rowWord_sum (v : Fin 3 → V) (f : V → ℝ) :
    (∑ r : Fin 4, ((rowWord v r).map f).sum) = 5 * ∑ j, f (v j) := by
  simp [rowWord, Fin.sum_univ_succ]
  ring

def rowRelator (X : V → U n) (v : Fin 3 → V) (b : Bool) (r : Fin 4) : U n :=
  eval X (rowWord v r) * signedUnitary n (rowSign b r)

def relatorError (X : V → U n) (v : Fin 3 → V) (b : Bool) (r : Fin 4) :
    Matrix n n ℂ :=
  (rowRelator X v b r : Matrix n n ℂ) - 1

def weightedEnergy (p : I → ℝ) (X : V → U n)
    (v : I → Fin 3 → V) (sgn : I → Bool) (S : Finset n) : ℝ :=
  ∑ i, p i * ((∑ r, ‖relatorError X (v i) (sgn i) r * cut S‖ ^ 2) +
    ∑ j, ‖(X (v i j) : Matrix n n ℂ) * cut S - cut S * X (v i j)‖ ^ 2)

/-- Compress each generator only once on the common chosen cut. Relative
squared error of the four row words is at most 25 times cut energy per
unit dimension, also under the full nonuniform occurrence law. -/
theorem rounded_row_budget (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (X : V → U n)
    (hInv : ∀ j, (X j : Matrix n n ℂ)ᴴ = X j)
    (v : I → Fin 3 → V) (sgn : I → Bool) (S : Finset n) (hS : S.Nonempty)
    (B : ℝ) (hB : weightedEnergy p X v sgn S ≤ B * (S.card : ℝ)) :
    ∃ Z : V → U S, (∀ j, Z j * Z j = 1) ∧
      (∑ i, p i * ∑ r, hsDistance (rowRelator (n := S) Z (v i) (sgn i) r) 1 ^ 2) ≤ 25 * B := by
  classical
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hX₂ (j : V) : (X j : Matrix n n ℂ) * X j = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, hInv j] using coe_star_mul_self (X j)
  choose Q hQ hQ₂ hRound using fun j : V =>
    compressed_sign_cut S (X j : Matrix n n ℂ) (hInv j) (hX₂ j)
  let Z (j : V) : U S := ⟨Q j, Unitary.mem_iff.2 (by
    rw [Matrix.star_eq_conjTranspose, hQ j]; exact ⟨hQ₂ j, hQ₂ j⟩)⟩
  refine ⟨Z, fun j => Subtype.ext (hQ₂ j), ?_⟩
  let R i (r : Fin 4) := ‖relatorError X (v i) (sgn i) r * cut S‖ ^ 2
  let C (j : V) := ‖(X j : Matrix n n ℂ) * cut S - cut S * X j‖ ^ 2
  let D (j : V) := deviation X Z (embed S) j ^ 2
  have hd (j : V) : D j ≤ C j := hRound j
  have hsingle (i : I) (r : Fin 4) :
      hsDistance (rowRelator (n := S) Z (v i) (sgn i) r) 1 ^ 2 * (S.card : ℝ) ≤
        5 * (R i r + ((rowWord (v i) r).map D).sum) := by
    apply (signed_word_error S hS X Z (rowWord (v i) r) (rowSign (sgn i) r)).trans
    have hlen : ((rowWord (v i) r).length + 1 : ℝ) ≤ 5 := by
      exact_mod_cast Nat.succ_le_succ (rowWord_length (v i) r)
    have hR : 0 ≤ R i r := sq_nonneg _
    have hD : 0 ≤ ((rowWord (v i) r).map D).sum := by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      exact sq_nonneg _
    exact mul_le_mul_of_nonneg_right (by simpa using hlen) (add_nonneg hR hD)
  have hrow (i : I) :
      (∑ r, hsDistance (rowRelator (n := S) Z (v i) (sgn i) r) 1 ^ 2) * (S.card : ℝ) ≤
        25 * ((∑ r, R i r) + ∑ j, C (v i j)) := by
    rw [Finset.sum_mul]
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun r _ => hsingle i r
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, rowWord_sum] at hh
    have hd' : (∑ j, D (v i j)) ≤ ∑ j, C (v i j) :=
      Finset.sum_le_sum fun j _ => hd (v i j)
    have hR : 0 ≤ ∑ r, R i r := Finset.sum_nonneg fun r _ => sq_nonneg _
    linarith only [hh, hd', hR]
  have hall := Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ =>
    mul_le_mul_of_nonneg_left (hrow i) (hp i)
  have hh : (∑ i, p i * ∑ r, hsDistance (rowRelator (n := S) Z (v i) (sgn i) r) 1 ^ 2) *
      (S.card : ℝ) ≤ 25 * weightedEnergy p X v sgn S := by
    rw [Finset.sum_mul]
    simp only [mul_assoc]
    apply hall.trans
    change (∑ i, p i * (25 * ((∑ r, R i r) + ∑ j, C (v i j)))) ≤
      25 * ∑ i, p i * ((∑ r, R i r) + ∑ j, C (v i j))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => le_of_eq (mul_left_comm _ _ _)
  exact le_of_mul_le_mul_right (hh.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hB (by norm_num))) hc

end Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedRounding
