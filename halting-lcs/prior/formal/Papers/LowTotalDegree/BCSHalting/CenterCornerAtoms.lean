module

public import Papers.LowTotalDegree.BCSHalting.CenterHeldAgreement
public import Papers.LowTotalDegree.BCSHalting.CornerCoordinateMatrix
import Mathlib.Tactic

/-! Center atoms of a selected rank-normalized corner. Labels outside
the cut become zero atoms, so the finite labels remain unchanged and
the real coefficient form is exactly transported. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterCornerAtoms
open Matrix Finset CenterSignRounding CenterMarkovBoundary
open CenterHeldAgreement CornerCoordinateMatrix CornerBasisTransfer CornerTraceScaling
open scoped BigOperators Matrix.Norms.Frobenius

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (A : Atoms J I) (s : J → Bool) (B : CornerCoordinates (cutProj A s))
local notation "D" => Matrix I I ℂ

def supportedAtom (j : J) : D := cutProj A s * A.p j

theorem supportedAtom_eq (j : J) : supportedAtom A s j = if s j then A.p j else 0 := by
  exact cut_atom A s j

theorem supportedAtom_mul (j k : J) :
    supportedAtom A s j * supportedAtom A s k = if j = k then supportedAtom A s j else 0 := by
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    by_cases hj : s j = true <;> simp [supportedAtom_eq, hj, A.mul]
  · by_cases hj : s j = true <;> by_cases hk : s k = true <;>
      simp [supportedAtom_eq, h, hj, hk, A.mul]

theorem supportedAtom_right (j : J) :
    supportedAtom A s j * cutProj A s = supportedAtom A s j := by
  rw [supportedAtom_eq]
  by_cases hj : s j = true
  · simp only [hj, ite_true]
    exact (atom_cut A s j).trans (ite_eq_left hj)
  · simp [hj]

theorem supportedAtom_sum : ∑ j, supportedAtom A s j = cutProj A s := by
  simp only [supportedAtom, ← Matrix.mul_sum, A.sum, Matrix.mul_one]

def coordLinear : D →ₗ[ℂ] Matrix (Fin (rank B)) (Fin (rank B)) ℂ where
  toFun := coords B
  map_add' X Y := by simp [coords, reduced, map_add]; rfl
  map_smul' c X := coords_scalar B c X

theorem coords_star (X : D) : coords B (star X) = star (coords B X) := by
  unfold coords
  rw [map_star]
  rfl

def atoms : Atoms J (Fin (rank B)) where
  p j := coords B (supportedAtom A s j)
  hermitian j := by
    change star (coords B (supportedAtom A s j)) = _
    rw [← coords_star, supportedAtom_eq]
    by_cases h : s j = true
    · simp only [h, ite_true, show star (A.p j) = A.p j from (A.hermitian j).eq]
    · simp [h]
  mul j k := by
    rw [← coords_mul B _ _ (supportedAtom_right A s j), supportedAtom_mul]
    by_cases h : j = k <;> simp [h, show coords B 0 = 0 from (coordLinear A s B).map_zero]
  sum := by
    change (∑ j, coordLinear A s B (supportedAtom A s j)) = _
    rw [← map_sum, supportedAtom_sum]
    exact coords_cut B

theorem form_transport (f : J → ℝ) :
    form (atoms A s B) f = coords B (cutProj A s * form A f) := by
  change (∑ j, (f j : ℂ) • coordLinear A s B (supportedAtom A s j)) = _
  simp only [form, Matrix.mul_sum, mul_smul_comm, ← map_smul, ← map_sum, supportedAtom]
  rfl

theorem form_transport_mask (f : J → ℝ) :
    form (atoms A s B) f = coords B (form A (fun j => if s j then f j else 0)) := by
  rw [form_transport]
  unfold cutProj
  rw [form_mul]
  congr 2
  funext j
  cases h : s j <;> simp [WeightedCutHilbert.indicator, h]

end Papers.LowTotalDegree.BCSHalting.CenterCornerAtoms
