module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterSpectralCovariance
import Mathlib.Tactic

/-! Every real center box represents a central element of an internal
subring, provided the finite atoms are central in the actual local
subrings. Tests against all bounded sequences suffice. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterInternalBox
open Filter Matrix Finset TracialMatrixQuotient
open CenterSignRounding TracialCenterSpectralCovariance

variable (dim : ℕ → ℕ) (l : Filter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A : ∀ i, Atoms (J i) (Fin (dim i)))
variable (C : ∀ i, Subalgebra ℂ (M dim i))

theorem center_form_mem (hAtoms : ∀ i j, (A i).p j ∈ C i)
    (f : ∀ i, J i → ℝ) (i : ℕ) : form (A i) (f i) ∈ C i := by
  unfold form
  apply sum_mem
  intro j _
  exact (C i).smul_mem (hAtoms i j) _

theorem center_form_commute (hAtoms : ∀ i j X, X ∈ C i → Commute X ((A i).p j))
    (f : ∀ i, J i → ℝ) (i : ℕ) (X : M dim i) (hX : X ∈ C i) :
    Commute X (form (A i) (f i)) := by
  unfold form
  apply Commute.sum_right
  intro j _
  change X * ((f i j : ℂ) • (A i).p j) = ((f i j : ℂ) • (A i).p j) * X
  rw [mul_smul_comm, smul_mul_assoc, (hAtoms i j X hX).eq]

theorem center_box_of_internal (R : Subring (RingQuotient dim l))
    (hInternal : ∀ x, x ∈ R ↔ ∃ Y : BSeq dim, (∀ i, Y.val i ∈ C i) ∧ q dim l Y = x)
    (hAtoms : ∀ i j, (A i).p j ∈ C i)
    (hComm : ∀ i j X, X ∈ C i → Commute X ((A i).p j))
    (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) :
    ∃ hR : q dim l (ofCoefficients dim A f hf) ∈ R,
      (⟨_, hR⟩ : R) ∈ Subring.center R := by
  let F : BSeq dim := ofCoefficients dim A f hf
  have hF : q dim l F ∈ R :=
    (hInternal _).2 ⟨F, center_form_mem dim A C hAtoms f, rfl⟩
  refine ⟨hF, Subring.mem_center_iff.mpr ?_⟩
  intro x
  obtain ⟨Y, hY, hRep⟩ := (hInternal x.val).1 x.property
  apply Subtype.ext
  change x.val * q dim l F = q dim l F * x.val
  rw [← hRep]
  have hc : Y * F = F * Y := by
    apply Subtype.ext
    funext i
    exact (center_form_commute dim A C hComm f i (Y.val i) (hY i)).eq
  calc
    _ = q dim l (Y * F) := ((q dim l).map_mul Y F).symm
    _ = q dim l (F * Y) := congrArg (q dim l) hc
    _ = _ := (q dim l).map_mul F Y

end Papers.LowTotalDegree.BCSHalting.CenterInternalBox
