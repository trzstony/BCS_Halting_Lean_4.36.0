module

public import Papers.LowTotalDegree.BCSHalting.CenterCornerAtoms
public import Papers.LowTotalDegree.BCSHalting.CornerSignIdentities
public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignModule
import Mathlib.Tactic

/-! A genuine finite sign of the ambient center remains a genuine
finite sign of the selected rank-coordinate center after compression. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterCornerSigns
open Filter Matrix CenterSignRounding CenterMarkovBoundary CenterCornerAtoms
open CornerBasisTransfer CornerCoordinateMatrix CornerSignIdentities
open TracialCenterSignModule TracialCenterSignRounding TracialUnitaryQuotient
open scoped Matrix.Norms.Frobenius

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (dim : ℕ → ℕ) (A : ∀ i, Atoms (J i) (Fin (dim i))) (s : ∀ i, J i → Bool)
variable (B : ∀ i, CornerCoordinates (cutProj (A i) (s i)))

theorem compressed_sign_eq (f : ∀ i, J i → ℝ)
    (hComm : ∀ i, Commute (signUnits dim A f i).val (cutProj (A i) (s i))) :
    (fun i => cornerUnitary (B i) (restrict (cutProj (A i) (s i))
      (cutProj_hermitian (A i) (s i)) (cutProj_sq (A i) (s i)) (signUnits dim A f i)
      (hComm i))) =
    signUnits (fun i => rank (B i)) (fun i => atoms (A i) (s i) (B i)) f := by
  funext i
  apply Subtype.ext
  rw [← coords_unitary]
  change coords (B i) (form (A i) (fun j => sign (f i j)) * cutProj (A i) (s i)) =
    form (atoms (A i) (s i) (B i)) (fun j => sign (f i j))
  rw [form_transport]
  exact congrArg (coords (B i)) (hComm i).eq

theorem compressed_sign_mem (l : Filter ℕ) (f : ∀ i, J i → ℝ)
    (hComm : ∀ i, Commute (signUnits dim A f i).val (cutProj (A i) (s i))) :
    TracialUnitaryQuotient.q l (fun i => rank (B i))
      (fun i => cornerUnitary (B i) (restrict (cutProj (A i) (s i))
        (cutProj_hermitian (A i) (s i)) (cutProj_sq (A i) (s i)) (signUnits dim A f i)
        (hComm i))) ∈
      signSubgroup (fun i => rank (B i)) l (fun i => atoms (A i) (s i) (B i)) := by
  rw [compressed_sign_eq]
  let b (i : ℕ) (j : J i) : ZMod 2 := if 0 ≤ f i j then 0 else 1
  refine ⟨Multiplicative.ofAdd b, ?_⟩
  change TracialUnitaryQuotient.q l (fun i => rank (B i))
    (bitUnits (fun i => rank (B i)) (fun i => atoms (A i) (s i) (B i)) b) = _
  rw [bitUnits_of_round]

end Papers.LowTotalDegree.BCSHalting.CenterCornerSigns
