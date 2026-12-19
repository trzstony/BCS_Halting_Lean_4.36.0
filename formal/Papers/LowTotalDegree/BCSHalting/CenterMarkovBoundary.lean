module
public import Papers.LowTotalDegree.BCSHalting.CenterMarkovWalk
public import Papers.LowTotalDegree.BCSHalting.WeightedCutHilbert
import Mathlib.Tactic

/-! Boundary of an actual center cut equals the squared Frobenius
commutator cost for the conjugation walk. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CenterMarkovBoundary
open Matrix Finset CenterSignRounding PolarCornerError CenterMarkovWalk
open WeightedCutBoundary WeightedCutHilbert SlofstraSixRows
open scoped BigOperators Matrix.Norms.Frobenius
variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
variable (A : Atoms J n)

noncomputable def cutProj (s : J → Bool) : Matrix n n ℂ := form A (indicator s)

theorem cutProj_sq (s : J → Bool) : cutProj A s * cutProj A s = cutProj A s := by
  unfold cutProj
  rw [form_mul]
  congr 1
  funext j
  unfold indicator
  cases s j <;> norm_num

theorem cutProj_hermitian (s : J → Bool) : (cutProj A s).IsHermitian :=
  form_hermitian A _

theorem cross_trace (U : unitary (Matrix n n ℂ)) (s : J → Bool) :
    (Matrix.trace (cutProj A s * ((U : Matrix n n ℂ) * cutProj A s *
      star (U : Matrix n n ℂ)))).re =
      ∑ i, ∑ j, if s i = true ∧ s j = true then overlap A U i j else 0 := by
  unfold cutProj
  rw [trace_form_mul]
  simp_rw [← Matrix.mul_assoc, overlap_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold indicator
  cases s i <;> cases s j <;> simp

theorem outgoing_boundary (U : unitary (Matrix n n ℂ)) (s : J → Bool) :
    boundary (overlap A U) s =
      (Matrix.trace (cutProj A s)).re -
        (Matrix.trace (cutProj A s * ((U : Matrix n n ℂ) * cutProj A s *
          star (U : Matrix n n ℂ)))).re := by
  rw [cross_trace, cutProj, trace_form]
  have hmass : (∑ i, weight A i * indicator s i) =
      ∑ i, ∑ j, if s i = true then overlap A U i j else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    unfold indicator
    cases s i <;> simp [overlap_rows]
  rw [hmass]
  unfold boundary
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  cases s i <;> cases s j <;> simp

theorem commutator_sq (U : unitary (Matrix n n ℂ)) (s : J → Bool) :
    ‖(U : Matrix n n ℂ) * cutProj A s - cutProj A s * (U : Matrix n n ℂ)‖ ^ 2 =
      2 * boundary (overlap A U) s := by
  let Q := cutProj A s
  let V : Matrix n n ℂ := U
  have hU : V * star V = 1 := Unitary.coe_mul_star_self U
  have he : (V * Q - Q * V) * star V = V * Q * star V - Q := by
    rw [Matrix.sub_mul, Matrix.mul_assoc Q V, hU, mul_one]
  have hnorm : ‖V * Q - Q * V‖ = ‖V * Q * star V - Q‖ := by
    rw [← he]
    exact (frobenius_mul_unitary (star U) _).symm
  have hnorm' : ‖V * Q * star V‖ = ‖Q‖ := by
    rw [show star V = ((star U : unitary (Matrix n n ℂ)) : Matrix n n ℂ) from rfl,
      frobenius_mul_unitary, frobenius_unitary_mul]
  have hQ : Qᴴ = Q := cutProj_hermitian A s
  have htrace : ‖Q‖ ^ 2 = Q.trace.re := by rw [norm_sq_gram, hQ, cutProj_sq]
  change ‖V * Q - Q * V‖ ^ 2 = _
  rw [hnorm, square_difference, hnorm', htrace, hQ, outgoing_boundary]
  ring

theorem outgoing_star_eq (U : unitary (Matrix n n ℂ)) (s : J → Bool) :
    boundary (overlap A (star U)) s = boundary (overlap A U) s := by
  rw [outgoing_boundary, outgoing_boundary, cross_trace, cross_trace]
  simp only [overlap_star]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [and_comm]

theorem lazy_cut_commutator {S : Type} [Fintype S] (U : S → unitary (Matrix n n ℂ))
    (s : J → Bool) :
    boundary (WeightedMarkovLazy.lazyWeight (reversibleWeight A U) (weight A)) s =
      (𝔼 u, ‖(U u : Matrix n n ℂ) * cutProj A s - cutProj A s *
        (U u : Matrix n n ℂ)‖ ^ 2) / 4 := by
  have hp (i j : J) :
      (if s i = true ∧ s j = false then
        WeightedMarkovLazy.lazyWeight (reversibleWeight A U) (weight A) i j else 0) =
        (if s i = true ∧ s j = false then reversibleWeight A U i j else 0) / 2 := by
    by_cases h : s i = true ∧ s j = false
    · have hne : i ≠ j := by rintro rfl; simp_all
      simp [h, WeightedMarkovLazy.lazyWeight, hne]
    · simp [h]
  unfold boundary
  simp_rw [hp, ← Finset.sum_div]
  have hr :
      (∑ i, ∑ j, if s i = true ∧ s j = false then reversibleWeight A U i j else 0) =
        𝔼 u, boundary (overlap A (U u)) s := by
    have hflip (i j : J) :
        (if s i = true ∧ s j = false then reversibleWeight A U i j else 0) =
          𝔼 u, ((if s i = true ∧ s j = false then overlap A (U u) i j else 0) +
            (if s i = true ∧ s j = false then overlap A (star (U u)) i j else 0)) / 2 := by
      by_cases h : s i = true ∧ s j = false <;> simp [h, reversibleWeight]
    simp_rw [hflip, ← Finset.expect_sum_comm, ← Finset.sum_div, Finset.sum_add_distrib]
    apply congrArg (Finset.expect Finset.univ)
    funext u
    change (boundary (overlap A (U u)) s + boundary (overlap A (star (U u))) s) / 2 = _
    rw [outgoing_star_eq]
    ring
  rw [hr]
  simp_rw [commutator_sq, ← Finset.mul_expect]
  ring

end Papers.LowTotalDegree.BCSHalting.CenterMarkovBoundary
