module

public import Papers.LowTotalDegree.BCSHalting.ALTActualMASA
import Mathlib.Tactic

/-! Exact quotient equality for the whole internal block diagonal and its
relative commutant. The statement quantifies over all quotient elements. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualMASAEndpoint

open Matrix Filter TracialMatrixQuotient TracialHilbertAction
open ALTTracialTransition ALTFiniteExpandingPartition ALTCoordinateQuotient
open ALTActualMASA ALTBoundedScalarPinch UniformWordProjections
open scoped Topology ComplexOrder

variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
local notation "M₀" => Matrix d d ℂ

theorem complexWeighted_mul {P : J → M₀} (hP : Partition P) (a b : J → ℂ) :
    complexWeighted P a * complexWeighted P b = complexWeighted P (fun i => a i * b i) := by
  classical
  unfold complexWeighted
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hP.idem]
  · intro j _ hij
    rw [smul_mul_assoc, mul_smul_comm, hP.orth _ _ (Ne.symm hij), smul_zero, smul_zero]

variable {k : Type} [Fintype k] [Nonempty k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ) (U : k → Units dim)
variable (gap : ℝ) (β : ℕ → ℝ)
variable (D : ∀ i, ExpandingPartition (fun j => U j i) gap (β i))

omit [Nonempty k] in
theorem diagonal_commutes (x y : RingQuotient dim Ω)
    (hx : Diagonal dim Ω U gap β D x) (hy : Diagonal dim Ω U gap β D y) : Commute x y := by
  obtain ⟨X, rfl, a, ha⟩ := hx
  obtain ⟨Y, rfl, b, hb⟩ := hy
  have hXY : X * Y = Y * X := by
    apply Subtype.ext
    funext i
    change X.val i * Y.val i = Y.val i * X.val i
    rw [ha i, hb i, complexWeighted_mul (blockPartition dim U gap β D i),
      complexWeighted_mul (blockPartition dim U gap β D i)]
    simp only [mul_comm]
  change q dim Ω X * q dim Ω Y = q dim Ω Y * q dim Ω X
  calc
    _ = q dim Ω (X * Y) := ((q dim (↑Ω : Filter ℕ)).map_mul' X Y).symm
    _ = q dim Ω (Y * X) := congrArg (q dim (↑Ω : Filter ℕ)) hXY
    _ = _ := (q dim (↑Ω : Filter ℕ)).map_mul' Y X

theorem diagonal_exact_iff (hGap : 0 < gap) (hβ : Tendsto β Ω (𝓝 0))
    (x : RingQuotient dim Ω) :
    Diagonal dim Ω U gap β D x ↔
      (∀ j, Commute (q dim Ω (unitaryMatrix dim (U j))) x) ∧
      ∀ y, Diagonal dim Ω U gap β D y → Commute y x := by
  constructor
  · intro hx
    exact ⟨diagonal_commutes_generators dim Ω U gap β D hβ x hx,
      fun y hy => diagonal_commutes dim Ω U gap β D y x hy hx⟩
  · rintro ⟨hu, hD⟩
    obtain ⟨X, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact diagonal_of_commuting dim Ω U gap β D hGap hβ X hu hD

end Papers.LowTotalDegree.BCSHalting.ALTActualMASAEndpoint
