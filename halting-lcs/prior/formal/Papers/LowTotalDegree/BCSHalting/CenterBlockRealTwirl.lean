module

public import Papers.LowTotalDegree.BCSHalting.CenterBlockAtoms
public import Papers.LowTotalDegree.BCSHalting.CenterAtomTransport
import Mathlib.Tactic

/-! On a Hermitian internal matrix, the exact finite twirl has real
center coefficients in any unitarily transported rank-class basis. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterBlockRealTwirl
open Matrix Finset CenterBlockTwirl CenterBlockAtoms CenterAtomTransport
open CenterSignRounding CenterSpectralContraction CenterScalarTwirl
open scoped BigOperators

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable (n r : J → ℕ)
local notation "IX" => (Σ j, Fin (n j) × Fin (r j))
local notation "B" j => Matrix (Fin (n j)) (Fin (n j)) ℂ
local notation "M" => Matrix K K ℂ

variable (T : Matrix (Σ j : J, Fin (n j) × Fin (r j))
  (Σ j : J, Fin (n j) × Fin (r j)) ℂ ≃⋆ₐ[ℂ] Matrix K K ℂ)

def transported (X : ∀ j, B j) : M := T (embed n r X)

def hermitianPart (X : ∀ j, B j) (j : J) : B j :=
  (1 / 2 : ℂ) • (X j + (X j)ᴴ)

omit [Fintype J] [DecidableEq J] in
theorem hermitianPart_isHermitian (X : ∀ j, B j) (j : J) :
    (hermitianPart n X j).IsHermitian := by
  change (hermitianPart n X j)ᴴ = _
  rw [hermitianPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose]
  simp [add_comm]

omit [DecidableEq K] in
theorem transported_hermitianPart (X : ∀ j, B j)
    (hX : (transported n r T X).IsHermitian) :
    transported n r T (hermitianPart n X) = transported n r T X := by
  have hh : hermitianPart n X = (1 / 2 : ℂ) • (X + fun j => (X j)ᴴ) := rfl
  rw [hh, transported, embed_smul, map_smul, map_add (embed n r), embed_star, map_add T]
  change (1 / 2 : ℂ) • (transported n r T X + T (star (embed n r X))) = _
  rw [map_star]
  change (1 / 2 : ℂ) • (transported n r T X + (transported n r T X)ᴴ) = _
  rw [hX.eq, ← two_smul ℂ, smul_smul]
  norm_num

variable [∀ j, NeZero (n j)]

def U (s : ∀ j, Choice (n j)) : unitary M := mapUnitary T (finiteTwist n r s)

theorem block_twirl_real (X : ∀ j, B j)
    (hX : ∀ j, (X j).IsHermitian) :
    ((Fintype.card (∀ j, Choice (n j)) : ℝ)⁻¹) •
      ∑ s, conjugate (U n r T s) (transported n r T X) =
      form (mapAtoms T (atoms n r)) (fun j => (Matrix.trace (X j)).re / n j) := by
  have hr (j : J) : ((Matrix.trace (X j)).re : ℂ) = Matrix.trace (X j) := by
    have hh : star (Matrix.trace (X j)) = Matrix.trace (X j) := by
      rw [← Matrix.trace_conjTranspose, (hX j).eq]
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im hh
      simp only [Complex.star_def, Complex.conj_im] at hi
      simp only [Complex.ofReal_im]
      linarith
  have ha := block_twirl_expect n r X
  rw [Finset.expect, card_univ, ← NNRat.cast_smul_eq_nnqsmul ℝ,
    NNRat.cast_inv, NNRat.cast_natCast] at ha
  simp only [U, transported, conjugate_map, map_avg, form_map, form_eq_embed]
  rw [ha]
  congr 2
  funext j
  congr 1
  rw [Complex.ofReal_div, hr j, Complex.ofReal_natCast, div_eq_inv_mul]

theorem block_twirl_real_of_transport (X : ∀ j, B j)
    (hX : (transported n r T X).IsHermitian) :
    ∃ f : J → ℝ,
      ((Fintype.card (∀ j, Choice (n j)) : ℝ)⁻¹) •
        ∑ s, conjugate (U n r T s) (transported n r T X) =
        form (mapAtoms T (atoms n r)) f := by
  have he := block_twirl_real n r T (hermitianPart n X) (hermitianPart_isHermitian n X)
  rw [transported_hermitianPart n r T X hX] at he
  exact ⟨_, he⟩

end Papers.LowTotalDegree.BCSHalting.CenterBlockRealTwirl
