module

public import Papers.LowTotalDegree.BCSHalting.AdjustedCheck
import Mathlib.Tactic

/-! Passage from full-list comparison to the disagreement outcomes of main.tex §3. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting
open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N Q A I : Type*} [Fintype N] [Fintype Q] [Fintype A] [Fintype I]

noncomputable def jointMass (p : Q → ℝ) (U : Q → A → A → I → Matrix N N ℂ) : ℝ :=
  ∑ x, p x * ∑ a, ∑ b, ∑ i, rectSquare (U x a b i)

noncomputable def offDiagMass [DecidableEq A] (p : Q → ℝ)
    (U : Q → A → A → I → Matrix N N ℂ) : ℝ :=
  ∑ x, p x * ∑ a, ∑ b ∈ univ.erase a, ∑ i, rectSquare (U x a b i)

noncomputable def diagMass (p : Q → ℝ) (U : Q → A → A → I → Matrix N N ℂ) : ℝ :=
  ∑ x, p x * ∑ a, ∑ i, rectSquare (U x a a i)

theorem jointMass_split [DecidableEq A] (p : Q → ℝ)
    (U : Q → A → A → I → Matrix N N ℂ) :
    jointMass p U = offDiagMass p U + diagMass p U := by
  have h (x : Q) (a : A) :
      (∑ b, ∑ i, rectSquare (U x a b i)) =
        (∑ b ∈ univ.erase a, ∑ i, rectSquare (U x a b i)) + ∑ i, rectSquare (U x a a i) :=
    (sum_erase_add _ _ (mem_univ a)).symm
  simp only [jointMass, offDiagMass, diagMass, h, sum_add_distrib, mul_add]

omit [Fintype A] in
private theorem masked_rectSquare [DecidableEq A] (a b : A) (Y : Matrix N N ℂ) :
    rectSquare (if b ≠ a then Y else 0) = if b ≠ a then rectSquare Y else 0 := by
  by_cases h : b ≠ a <;> simp [h, rectSquare]

theorem offDiagMass_comparison [DecidableEq A] (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (U V : Q → A → A → I → Matrix N N ℂ) :
    Real.sqrt (offDiagMass p U) ≤ Real.sqrt (offDiagMass p V) +
      Real.sqrt (jointMass p (fun x a b i => U x a b i - V x a b i)) := by
  let mask (T : Q → A → A → I → Matrix N N ℂ) (x : Q) (j : A × A × I) :=
    if j.2.1 ≠ j.1 then T x j.1 j.2.1 j.2.2 else 0
  let Ds (x : Q) (a b : A) (i : I) := U x a b i - V x a b i
  have hmass (T : Q → A → A → I → Matrix N N ℂ) :
      (∑ x, p x * ∑ j, rectSquare (mask T x j)) = offDiagMass p T := by
    simp only [mask, Fintype.sum_prod_type, masked_rectSquare, offDiagMass]
    refine sum_congr rfl fun x _ => congrArg (p x * ·) (sum_congr rfl fun a _ => ?_)
    rw [show univ.erase a = univ.filter (fun b : A => b ≠ a) by
      ext b; simp, Finset.sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : b ≠ a <;> simp [h]
  have he (x : Q) (j : A × A × I) : mask V x j + mask Ds x j = mask U x j := by
    by_cases h : j.2.1 = j.1 <;> simp [mask, h, Ds]
  have htri := rectSquare_weighted_triangle p hp (mask V) (mask Ds)
  simp only [he, hmass] at htri
  apply htri.trans
  gcongr
  unfold offDiagMass jointMass
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun b _ _ => ?_)
    (hp x)
  refine sum_nonneg fun i _ => ?_
  exact
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (Ds x a b i)).trace_nonneg).1

end Papers.LowTotalDegree.BCSHalting
