module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseFourier
public import Papers.LowTotalDegree.BCSHalting.CVYBaseMetric
import Mathlib.Tactic

/-! The exact finite expectations over the two arbitrary-unitary masks
and the comparison's separately uniform binary functional. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset Cslib.Quantum TraceCharacter StrategyMatrix
open MixedBlock (prob)
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius

variable {D I J : Type} [Fintype D] [DecidableEq D]
variable [Fintype I] [decI : DecidableEq I] [Fintype J] [DecidableEq J]

local notation "Mat" => Matrix D D ℂ

omit [DecidableEq D] in
private theorem normTrace_expect {B : Type} [Fintype B] (X : B → Mat) :
    normTrace (𝔼 b : B, X b) = 𝔼 b : B, normTrace (X b) :=
  map_expect (normTrace.restrictScalars ℚ≥0) X univ

omit [Fintype D] [DecidableEq D] in
private theorem adj_expect {B : Type} [Fintype B] (X : B → Mat) :
    (𝔼 b : B, X b)ᴴ = 𝔼 b : B, (X b)ᴴ := by
  rw [expect_matrix_eq, expect_matrix_eq, conjTranspose_smul, star_trivial, conjTranspose_sum]

omit [DecidableEq D] in
private theorem normTrace_expect_pair {B C : Type} [Fintype B] [Fintype C]
    (X : B → Mat) (Y : C → Mat) :
    normTrace ((𝔼 b : B, X b)ᴴ * (𝔼 c : C, Y c)) =
      𝔼 b : B, 𝔼 c : C, normTrace ((X b)ᴴ * Y c) := by
  classical
  rw [adj_expect]
  have h : (𝔼 b : B, (X b)ᴴ) * (𝔼 c : C, Y c) =
      𝔼 b : B, 𝔼 c : C, (X b)ᴴ * Y c :=
    Fintype.expect_mul_expect (fun b => (X b)ᴴ) Y
  rw [h]
  simp_rw [normTrace_expect]

/-- Exact four-to-one comparison between the average squared defect of
the length-four parity word and the corresponding physical parity error. -/
theorem parityRelator_average_exact [Nonempty D] (U : Bits I → unitary Mat)
    (V : Bits J → unitary Mat) (p : Bits I) (q : Bits J) :
    (𝔼 t : Bits I, 𝔼 u : Bits J,
      hsSq ((((shiftUnitary U t p)⁻¹ * shiftUnitary V u q : unitary Mat) : Mat) - 1)) =
      4 * prob (maxDensity D) (transposePOVM (fourierPOVM U)) (fourierPOVM V)
        (fun a b => a ⬝ᵥ p ≠ b ⬝ᵥ q) := by
  have hU : (fourierObservable U p)ᴴ = fourierObservable U p :=
    parityObservable_hermitian (fourierPOVM U) _
  rw [parityDisagreement_eq]
  change _ = 2 - 2 * normTrace (fourierObservable U p * fourierObservable V q)
  simp only [hsSq_relator_unitary, hsSq_unitary_sub, expect_sub_distrib, Fintype.expect_const]
  simp only [← smul_eq_mul (2 : ℝ), ← smul_expect]
  rw [← normTrace_expect_pair, ← fourierObservable_eq, ← fourierObservable_eq, hU]


/-- An independent uniform mask separates two distinct binary vectors
with probability exactly one half. -/
theorem uniformMask_separates (x y : Bits I) :
    (𝔼 w : Bits I, (if x ⬝ᵥ w ≠ y ⬝ᵥ w then (1 : ℝ) else 0)) =
      if x ≠ y then (1 / 2 : ℝ) else 0 := by
  have hdec : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  classical
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_left h]
    let f : Bits I → ℝ := fun w => bitSign (x ⬝ᵥ w) * bitSign (y ⬝ᵥ w)
    have hf : (𝔼 w, f w) = 0 := by
      rw [Fintype.expect_eq_sum_div_card]
      simp only [f, ← bitVectorSign, sum_vectorSign_pair, ite_eq_right h, zero_div]
    have he (w : Bits I) :
        (if x ⬝ᵥ w ≠ y ⬝ᵥ w then (1 : ℝ) else 0) = (1 - f w) / 2 := by
      have cases_bit (c : Bit) : c = 0 ∨ c = 1 := by
        fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl
      dsimp only [f]
      rcases cases_bit (x ⬝ᵥ w) with hx | hx <;> rcases cases_bit (y ⬝ᵥ w) with hy | hy <;>
        norm_num [hx, hy, bitSign, show (0 : Bit) ≠ 1 by decide,
          show (1 : Bit) ≠ 0 by decide]
    simp only [he]
    rw [← expect_div univ (fun w => 1 - f w) 2]
    rw [expect_sub_distrib, Fintype.expect_const, hf, sub_zero]

end Papers.LowTotalDegree.BCSHalting.CVYBase
