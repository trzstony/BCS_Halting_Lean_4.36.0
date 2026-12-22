module

public import Papers.LowTotalDegree.BCSHalting.RecoveryReadout
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic

/-! The degree-one codewords delivered by the one-bit affine line test are
exactly affine functions. Coefficients are read using the origin and the
standard coordinate vectors, independently of the other question. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryAffineWords

open Finset Matrix MvPolynomial RecoveryReadout

variable {F : Type} [Field F] {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem exponent_zero_or_single (d : I →₀ ℕ) (h : (d.sum fun _ e => e) ≤ 1) :
    d = 0 ∨ ∃ i, d = Finsupp.single i 1 := by
  classical
  by_cases hd : d = 0
  · exact Or.inl hd
  · have hpos : 0 < d.sum fun _ e => e := by
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
        (single_le_sum (fun i _ => Nat.zero_le (d i)) (Finsupp.mem_support_iff.mpr hi))
    exact Or.inr ((Finsupp.sum_eq_one_iff d).mp (by omega))

private theorem eval_monomial_affine (d : I →₀ ℕ) (c : F) (x : I → F)
    (hd : (d.sum fun _ e => e) ≤ 1) :
    eval x (monomial d c) =
      (if d = 0 then c else 0) + ∑ i, if d = Finsupp.single i 1 then c * x i else 0 := by
  rcases exponent_zero_or_single d hd with h | ⟨i, h⟩ <;> subst d
  · have hn (i : I) : 0 ≠ (Finsupp.single i 1 : I →₀ ℕ) :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp only [eval_monomial, Finsupp.prod_zero_index, mul_one, ite_true, hn, ite_false,
      sum_const_zero, add_zero]
  · have hi (j : I) : (Finsupp.single i 1 : I →₀ ℕ) = Finsupp.single j 1 ↔ i = j :=
      (Finsupp.single_left_injective one_ne_zero).eq_iff
    simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, pow_one,
      Finsupp.single_ne_zero.mpr one_ne_zero, ite_false, hi, sum_ite_eq, mem_univ, ite_true,
      zero_add]

omit [Fintype I] in
private theorem support_selector (P : MvPolynomial I F) (e : I →₀ ℕ) (z : F) :
    (∑ d ∈ P.support, if d = e then P.coeff d * z else 0) = P.coeff e * z := by
  simp only [sum_ite_eq', mem_support_iff]
  split <;> rename_i h
  · rfl
  · have he : P.coeff e = 0 := not_ne_iff.mp (fun hc => h (mem_support_iff.mpr hc))
    simp only [he, zero_mul]

omit [DecidableEq I] in
/-- A genuinely affine formula for the evaluation of any degree-one polynomial. -/
theorem eval_degree_one (P : MvPolynomial I F) (hP : P.totalDegree ≤ 1) (x : I → F) :
    eval x P = (x ⬝ᵥ (fun i => P.coeff (Finsupp.single i 1))) + P.coeff 0 := by
  classical
  calc
    eval x P = ∑ d ∈ P.support, eval x (monomial d (P.coeff d)) := by
      rw [← map_sum, ← P.as_sum]
    _ = (∑ d ∈ P.support, if d = 0 then P.coeff d else 0) +
        ∑ d ∈ P.support, ∑ i, if d = Finsupp.single i 1 then P.coeff d * x i else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun d hd => eval_monomial_affine d (P.coeff d) x
        ((le_totalDegree hd).trans hP)
    _ = _ := by
      have h₀ := support_selector P 0 1
      simp only [mul_one] at h₀
      have h₁ : (∑ d ∈ P.support, ∑ i, if d = Finsupp.single i 1 then P.coeff d * x i else 0) =
          ∑ i, P.coeff (Finsupp.single i 1) * x i := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => support_selector P (Finsupp.single i 1) (x i)
      rw [h₀, h₁, dotProduct, add_comm]
      congr 1
      exact sum_congr rfl fun i _ => mul_comm _ _

/-- A canonical coefficient readout on every point table, whether or not
the table is a codeword. Only its values on the code will be used. -/
def readRight (w : (I → F) → F) : RightCoeffs F I :=
  (fun i => w (Pi.single i 1) - w 0, w 0)

/-- The last coordinate of the x point is the spare coordinate t. -/
def readLeft {n : ℕ} (w : (Fin (n + 1) → F) → F) : LeftCoeffs F (Fin n) :=
  (fun i => (readRight w).1 i.castSucc, (readRight w).1 (Fin.last n), (readRight w).2)

theorem readRight_spec {w : (I → F) → F} (a : I → F) (c : F)
    (h : ∀ x, w x = x ⬝ᵥ a + c) : readRight w = (a, c) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [readRight, h, zero_dotProduct, zero_add, single_dotProduct, one_mul,
      add_sub_cancel_right]
  · simp only [readRight, h, zero_dotProduct, zero_add]

variable [Fintype F] [DecidableEq F]

/-- Every supported point table of the degree-one Reed–Muller code is
evaluated exactly by its canonical coefficient readout. -/
theorem readRight_eval {n : ℕ} {w : (Fin n → F) → F} (hw : w ∈ EndToEnd.code F n 1)
    (x : Fin n → F) : w x = x ⬝ᵥ (readRight w).1 + (readRight w).2 := by
  classical
  obtain ⟨P, hP, he⟩ : ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ 1 ∧
      ∀ x, w x = eval x P := (mem_filter.mp hw).2
  have h (x : Fin n → F) := (he x).trans (eval_degree_one P hP x)
  rw [readRight_spec _ _ h]
  exact h x

/-- In x coordinates the affine evaluation splits into h, spare t, and
the constant term, with the actual sampler's point identification. -/
theorem readLeft_eval {n : ℕ} {w : (Fin (n + 1) → F) → F}
    (hw : w ∈ EndToEnd.code F (n + 1) 1) (h : Fin n → F) (t : F) :
    w (Fin.snoc h t) = h ⬝ᵥ (readLeft w).1 + t * (readLeft w).2.1 + (readLeft w).2.2 := by
  rw [readRight_eval hw (Fin.snoc h t)]
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, readLeft]

end Papers.LowTotalDegree.BCSHalting.RecoveryAffineWords
