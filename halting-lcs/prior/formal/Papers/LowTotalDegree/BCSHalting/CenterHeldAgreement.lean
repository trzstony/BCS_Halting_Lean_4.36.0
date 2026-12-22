module
public import Papers.LowTotalDegree.BCSHalting.HeldWalkError
public import Papers.LowTotalDegree.BCSHalting.CenterMarkovBoundary
public import Papers.LowTotalDegree.BCSHalting.CornerPolarConjugation
import Mathlib.Tactic

/-! A single actual center cut compresses the conditional expectation
entrywise. The finite held walk has precisely the expected extra
holding coefficient, with squared Frobenius cost at most its exit mass. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterHeldAgreement
open Matrix Finset CenterSignRounding CenterMarkovWalk CenterMarkovBoundary
open HeldWalkError WeightedCutBoundary WeightedCutHilbert WeightedMarkovLazy
open CornerPolarConjugation
open scoped BigOperators Matrix.Norms.Frobenius
variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S] [Nonempty S]
variable (A : Atoms J n)
local notation "M" => Matrix n n ℂ

theorem atom_cut (s : J → Bool) (i : J) :
    A.p i * cutProj A s = if s i = true then A.p i else 0 := by
  unfold cutProj form
  simp only [Matrix.mul_sum, mul_smul_comm, A.mul, smul_ite, smul_zero, sum_ite_eq,
    mem_univ, ite_true]
  cases hi : s i <;> simp [hi, indicator]

theorem cut_atom (s : J → Bool) (i : J) :
    cutProj A s * A.p i = if s i = true then A.p i else 0 := by
  have h := congrArg Matrix.conjTranspose (atom_cut A s i)
  simpa only [conjTranspose_mul, (A.hermitian i).eq, (cutProj_hermitian A s).eq,
    apply_ite, conjTranspose_zero] using h

theorem coeff_cut (s : J → Bool) (X : M) (i : J) :
    coeff A (cutProj A s * X * cutProj A s) i =
      if s i = true then coeff A X i else 0 := by
  rw [coeff, ← Matrix.mul_assoc, ← Matrix.mul_assoc, atom_cut]
  by_cases hi : s i = true
  · rw [ite_eq_left hi, ite_eq_left hi, Matrix.trace_mul_comm (A.p i * X) (cutProj A s),
      ← Matrix.mul_assoc, cut_atom, ite_eq_left hi]
    rfl
  · rw [ite_eq_right hi, ite_eq_right hi]
    simp

noncomputable def rawWalk (U : S → unitary M) := lazyWeight (reversibleWeight A U) (weight A)

def lazyCoeff (U : S → unitary M) (f : J → ℝ) (i : J) : ℝ :=
  f i / 2 + (𝔼 s, (coeff A ((U s : M) * form A f * star (U s : M)) i +
    coeff A ((star (U s) : M) * form A f * star (star (U s) : M)) i) / 4)

def cutCoeff (U : S → unitary M) (s : J → Bool) (f : J → ℝ) (i : J) : ℝ :=
  if s i = true then lazyCoeff A U f i else 0

def heldCoeff (U : S → unitary M) (s : J → Bool) (f : J → ℝ) (i : J) : ℝ :=
  (if s i = true then (∑ j, if s j = true then rawWalk A U i j * f j else 0) / weight A i else 0) +
    holding (weight A) (rawWalk A U) s f i

theorem held_center_error (U : S → unitary M) (s : J → Bool) (f : J → ℝ)
    (hs : ∀ j, s j = false → f j = 0) (hf : ∀ j, |f j| ≤ 1) :
    ‖form A (heldCoeff A U s f) - form A (cutCoeff A U s f)‖ ^ 2 ≤
      boundary (rawWalk A U) s := by
  rw [form_sub, norm_sq_form]
  have hprod (i : J) : weight A i * (heldCoeff A U s f i - cutCoeff A U s f i) ^ 2 =
      weight A i * (holding (weight A) (rawWalk A U) s f i) ^ 2 := by
    by_cases hi : s i = true
    · by_cases hμ : weight A i = 0
      · simp only [hμ, zero_mul]
      have he := lazy_weight_operator A U f i
      change weight A i * lazyCoeff A U f i = ∑ j, rawWalk A U i j * f j at he
      have hCrop : (∑ j, if s j = true then rawWalk A U i j * f j else 0) =
          ∑ j, rawWalk A U i j * f j := by
        apply sum_congr rfl
        intro j _
        by_cases hj : s j = true
        · rw [ite_eq_left hj]
        · simp [hj, hs j (Bool.eq_false_iff.mpr hj)]
      rw [heldCoeff, cutCoeff, ite_eq_left hi, ite_eq_left hi, hCrop, ← he,
        mul_div_cancel_left₀ _ hμ, add_sub_cancel_left]
    · simp [heldCoeff, cutCoeff, holding, hi]
  simp_rw [hprod]
  refine holding_cost _ _ _ _ ?_ ?_ hf
  · exact lazy_nonneg _ _ (reversible_nonneg A U) (weight_nonneg A)
  · exact lazy_rows _ _ (reversible_rows A U)

end Papers.LowTotalDegree.BCSHalting.CenterHeldAgreement
