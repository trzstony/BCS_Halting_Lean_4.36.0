module

public import Papers.LowTotalDegree.BCSHalting.TracialHilbertCore
import Mathlib.Tactic

/-! A self-adjoint element of an internal star-closed complex
matrix algebra has exactly Hermitian coordinate representatives. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialInternalHermitian
open Matrix Filter TracialMatrixQuotient TracialQuotientStar TracialHilbertCore

variable {ι : Type} (dim : ι → ℕ) (l : Filter ι)

def selfAdjointPart (Y : BSeq dim) : BSeq dim := (1 / 2 : ℂ) • (Y + star Y)

theorem selfAdjointPart_val (Y : BSeq dim) (i : ι) :
    (selfAdjointPart dim Y).val i = (1 / 2 : ℂ) • (Y.val i + (Y.val i)ᴴ) := rfl

theorem selfAdjointPart_hermitian (Y : BSeq dim) (i : ι) :
    ((selfAdjointPart dim Y).val i).IsHermitian := by
  change ((selfAdjointPart dim Y).val i)ᴴ = _
  rw [selfAdjointPart_val, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose]
  simp [add_comm]

theorem selfAdjointPart_q (Y : BSeq dim) (hY : star (q dim l Y) = q dim l Y) :
    q dim l (selfAdjointPart dim Y) = q dim l Y := by
  let c : ℂ := 1 / 2
  have hc : q dim l (algebraMap ℂ (BSeq dim) c) = algebraMap ℂ (RingQuotient dim l) c := rfl
  have he : selfAdjointPart dim Y = algebraMap ℂ (BSeq dim) c * (Y + star Y) :=
    Algebra.smul_def c _
  rw [he, (q dim l).map_mul, hc, (q dim l).map_add, ← star_q, hY]
  change algebraMap ℂ (RingQuotient dim l) c * (q dim l Y + q dim l Y) = _
  rw [← Algebra.smul_def]
  have h₂ : (2 : ℂ) • q dim l Y = q dim l Y + q dim l Y := two_smul ℂ _
  rw [← h₂, smul_smul]
  have h₁ : c * (2 : ℂ) = 1 := by norm_num [c]
  rw [h₁, one_smul]

theorem exists_internal_hermitian
    (C : ∀ i, Subalgebra ℂ (M dim i))
    (hC : ∀ i (X : M dim i), X ∈ C i → Xᴴ ∈ C i)
    {x : RingQuotient dim l} (hx : star x = x)
    (hRep : ∃ Y : BSeq dim, (∀ i, Y.val i ∈ C i) ∧ q dim l Y = x) :
    ∃ Y : BSeq dim, (∀ i, Y.val i ∈ C i) ∧
      (∀ i, (Y.val i).IsHermitian) ∧ q dim l Y = x := by
  obtain ⟨Y, hY, hq⟩ := hRep
  have hStar : star (q dim l Y) = q dim l Y := by rw [hq, hx]
  refine ⟨selfAdjointPart dim Y, ?_, selfAdjointPart_hermitian dim Y,
    (selfAdjointPart_q dim l Y hStar).trans hq⟩
  intro i
  rw [selfAdjointPart_val]
  exact (C i).smul_mem ((C i).add_mem (hY i) (hC i _ (hY i))) _

end Papers.LowTotalDegree.BCSHalting.TracialInternalHermitian
