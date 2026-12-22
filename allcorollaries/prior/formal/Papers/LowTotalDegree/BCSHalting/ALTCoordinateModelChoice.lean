module

public import Papers.LowTotalDegree.BCSHalting.ALTRankAlgebraData
public import Papers.LowTotalDegree.BCSHalting.ALTExpectationInternal
import Mathlib.Tactic

/-! Choose coordinate rank algebras on the good indices and a tautological
rank algebra elsewhere, then identify the tracial quotient model exactly. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCoordinateModelChoice

open Matrix Filter TracialMatrixQuotient TracialDenseBounds TracialHilbertAction
open CenterRankExpectation CenterRankExpectationLimit CenterRankExpectationActual
open ALTContractionLift ALTActualGapSmoothing ALTTracialTransition ALTDiagonalPowers
open ALTMatrixSmoothing ALTExpectationInternal ALTRankAlgebraData
open scoped Topology Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem exists_default (i : ℕ) : Nonempty (Data (d := Fin (dim i))) := by
  let z : Fin 0 → ℕ := fun j => j.elim0
  let _ : ∀ c, NeZero (z c) := fun c => c.elim0
  exact exists_data z z (fun c => c.elim0) ⟨fun c => c.elim0, fun u => u.1.elim0⟩

def expectation {d : Type} [Fintype d] [DecidableEq d] (A : Data (d := d)) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  let _ : Fintype A.J := A.fintype
  let _ : DecidableEq A.J := A.decEq
  CenterRankExpectation.ambient A.size A.mult A.transport

variable {k l : Type} [Fintype l] [Nonempty l]
variable (U : k → Units dim) (V : l → Units dim) (N : ℕ → ℕ) (ε : ℕ → ℝ)

def Good (i : ℕ) (A : Data (d := Fin (dim i))) : Prop :=
  ∀ X : Tests dim i,
    norm₂ dim i ((transition (fun g => V g i) ^ N i) X.val - expectation A X.val) ≤ ε i

omit [Nonempty l] in
theorem choose_good (h : ∀ᶠ i in (↑Ω : Filter ℕ), ∃ A, Good dim V N ε i A) :
    ∃ A : ∀ i, Data (d := Fin (dim i)), ∀ᶠ i in (↑Ω : Filter ℕ), Good dim V N ε i (A i) := by
  classical
  let A (i : ℕ) : Data (d := Fin (dim i)) :=
    if hh : ∃ A, Good dim V N ε i A then Classical.choose hh
      else Classical.choice (exists_default dim i)
  refine ⟨A, ?_⟩
  filter_upwards [h] with i hi
  rw [show A i = Classical.choose hi by simp only [A, dite_eq_left hi]]
  exact Classical.choose_spec hi

set_option maxHeartbeats 950000 in
-- Register the dependent coordinate instances and compare both actual lifts.
theorem model_of_good_coordinates (hε : Tendsto ε Ω (𝓝 0))
    (h : ∀ᶠ i in (↑Ω : Filter ℕ), ∃ A, Good dim V N ε i A)
    (hPower : ∀ X : ∀ i, Tests dim i, dense dim Ω (variablePower dim V N (boundedLift dim X)) =
      familyProjection dim Ω U (dense dim Ω (boundedLift dim X))) :
    ∃ A : ∀ i, Data (d := Fin (dim i)),
      let _ : ∀ i, Fintype (A i).J := fun i => (A i).fintype
      let _ : ∀ i, DecidableEq (A i).J := fun i => (A i).decEq
      let _ : ∀ i j, NeZero ((A i).mult j) := fun i j => (A i).mult_pos j
      Model dim Ω (fun i => (A i).size) (fun i => (A i).mult) (fun i => (A i).transport) U := by
  obtain ⟨A, hA⟩ := choose_good dim Ω V N ε h
  let _ : ∀ i, Fintype (A i).J := fun i => (A i).fintype
  let _ : ∀ i, DecidableEq (A i).J := fun i => (A i).decEq
  let _ : ∀ i j, NeZero ((A i).mult j) := fun i j => (A i).mult_pos j
  refine ⟨A, ?_⟩
  exact model_of_power_comparison dim Ω (fun i => (A i).size) (fun i => (A i).mult)
    (fun i => (A i).transport) U V N ε hε hA hPower

end Papers.LowTotalDegree.BCSHalting.ALTCoordinateModelChoice
