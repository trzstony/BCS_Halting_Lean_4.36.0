module

public import Papers.LowTotalDegree.BCSHalting.SlofstraSixRows
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! Quantitative obstruction in the restriction step of the base LCS
compiler. The certified deduction bounds only the number of conjugated
relators and is independent of the matrix dimension. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap

open Matrix SlofstraSixRows
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
abbrev U (n : Type) [Fintype n] [DecidableEq n] := unitary (Matrix n n ℂ)

theorem hs_mul_le (a b c d : U n) :
    hsDistance (a * b) (c * d) ≤ hsDistance a c + hsDistance b d := by
  simpa only [hsDistance_right, hsDistance_left] using
    hsDistance_triangle (a * b) (c * b) (c * d)

theorem hs_conj_eq (g a : U n) :
    hsDistance (g * a * g⁻¹) 1 = hsDistance a 1 := by
  calc
    _ = hsDistance (g * a * g⁻¹) (g * 1 * g⁻¹) := by rw [mul_one, mul_inv_cancel]
    _ = _ := by rw [hsDistance_right, hsDistance_left]

theorem hs_inv_one (a : U n) : hsDistance a⁻¹ 1 = hsDistance a 1 := by
  have h := hsDistance_left a a⁻¹ 1
  rw [mul_inv_cancel, mul_one, hsDistance_symm 1] at h
  exact h.symm

/-- A finite normal-closure deduction is certified by explicit conjugated
signed relators. Boolean true takes the inverse of the relator. -/
structure Factor (n : Type) [Fintype n] [DecidableEq n] where
  conjugator : U n
  relator : U n
  inverse : Bool

def Factor.eval (f : Factor n) : U n :=
  f.conjugator * (if f.inverse then f.relator⁻¹ else f.relator) * f.conjugator⁻¹

theorem factor_dist (f : Factor n) : hsDistance f.eval 1 = hsDistance f.relator 1 := by
  rw [Factor.eval, hs_conj_eq]
  cases f.inverse <;> simp [hs_inv_one]

theorem certificate_bound (factors : List (Factor n)) (δ : ℝ)
    (hδ : ∀ f ∈ factors, hsDistance f.relator 1 ≤ δ) :
    hsDistance (factors.map Factor.eval).prod 1 ≤ factors.length * δ := by
  induction factors with
  | nil => simp [hsDistance]
  | cons f tail ih =>
    have hf := hδ f List.mem_cons_self
    rw [← factor_dist f] at hf
    have ht := ih (fun g hg => hδ g (List.mem_cons_of_mem _ hg))
    have h := hs_mul_le f.eval (tail.map Factor.eval).prod 1 1
    rw [one_mul] at h
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [hf, ht, h]

theorem commutator_dist (w a : U n) :
    hsDistance (w * a * w⁻¹ * a⁻¹) 1 ≤ 2 * hsDistance w 1 := by
  have h := hs_mul_le w (a * w⁻¹ * a⁻¹) 1 1
  rw [one_mul, hs_conj_eq, hs_inv_one] at h
  rw [show w * a * w⁻¹ * a⁻¹ = w * (a * w⁻¹ * a⁻¹) by simp only [mul_assoc]]
  linarith

/-- The squared normalized distances of a unitary and its negative from
the identity sum to four. This is the Frobenius parallelogram identity. -/
theorem hs_dist_pm_one [Nonempty n] (u : U n) :
    hsDistance u 1 ^ 2 + hsDistance (-u) 1 ^ 2 = 4 := by
  let A : Matrix n n ℂ := u
  have hA : Aᴴ * A = 1 := Unitary.coe_star_mul_self u
  have hpos (P : Matrix n n ℂ) : 0 ≤ (Matrix.trace (Pᴴ * P)).re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self P).trace_nonneg).1
  have hadd : (A - 1)ᴴ * (A - 1) + (-A - 1)ᴴ * (-A - 1) =
      (4 : ℂ) • (1 : Matrix n n ℂ) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, hA, Matrix.mul_one,
      Matrix.one_mul]
    module
  have htrace : (Matrix.trace ((A - 1)ᴴ * (A - 1))).re +
      (Matrix.trace ((-A - 1)ᴴ * (-A - 1))).re = 4 * (Fintype.card n : ℝ) := by
    rw [← Complex.add_re, ← Matrix.trace_add, hadd, Matrix.trace_smul, Matrix.trace_one]
    simp
  have hcard : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hOne : ((1 : U n) : Matrix n n ℂ) = 1 := rfl
  simp only [hsDistance, hOne, Unitary.coe_neg, div_pow, frobenius_eq_sqrt_trace,
    Real.sq_sqrt (hpos _), Real.sq_sqrt hcard.le]
  rw [← add_div, htrace, mul_div_cancel_right₀ _ hcard.ne']

/-- Two short derivations in the solution group force the old distinguished
word to be farther than one-half from the identity, as required in the no
case of the base compiler. One bound comes from the marker commutator and
the second from its sign-changing conjugacy. -/
theorem word_survives_of_marker [Nonempty n] (w a j t : U n)
    (hcomm : hsDistance j (w * a * w⁻¹ * a⁻¹) ≤ 1 / 4)
    (hflip : hsDistance (t * j * t⁻¹) (-j) ≤ 1 / 4) :
    1 / 2 < hsDistance w 1 := by
  by_contra! hw
  have h₁ : hsDistance j 1 ≤ 5 / 4 := by
    linarith only [hsDistance_triangle j (w * a * w⁻¹ * a⁻¹) 1, hcomm,
      commutator_dist w a, hw]
  have h₂ : hsDistance (-j) 1 ≤ 3 / 2 := by
    have hh := hsDistance_triangle (-j) (t * j * t⁻¹) 1
    rw [hsDistance_symm (-j) (t * j * t⁻¹), hs_conj_eq] at hh
    linarith only [hh, hflip, h₁]
  have hn (g : U n) : 0 ≤ hsDistance g 1 := by unfold hsDistance; positivity
  have hs₁ := (sq_le_sq₀ (hn j) (by norm_num : 0 ≤ (5 / 4 : ℝ))).2 h₁
  have hs₂ := (sq_le_sq₀ (hn (-j)) (by norm_num : 0 ≤ (3 / 2 : ℝ))).2 h₂
  linarith only [hs₁, hs₂, hs_dist_pm_one j]

/-- Use an explicit positive derivation length bound N to select the tolerance
for every relator in a normal-closure deduction. -/
theorem certificate_min_bound (factors : List (Factor n)) (N : ℕ) (hN : 0 < N)
    (hL : factors.length ≤ N) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ f ∈ factors, hsDistance f.relator 1 ≤ min d (1 / 4) / N) :
    hsDistance (factors.map Factor.eval).prod 1 ≤ min d (1 / 4) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (certificate_bound factors _ h).trans
  have hLr : (factors.length : ℝ) ≤ N := by exact_mod_cast hL
  calc
    _ ≤ (N : ℝ) * (min d (1 / 4) / N) :=
      mul_le_mul_of_nonneg_right hLr (div_nonneg (le_min hd (by norm_num)) hNr.le)
    _ = _ := by field_simp

end Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
