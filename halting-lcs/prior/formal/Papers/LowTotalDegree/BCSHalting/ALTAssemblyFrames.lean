module
public import Papers.LowTotalDegree.BCSHalting.ALTCornerGapFrame
public import Papers.LowTotalDegree.BCSHalting.CenterRankClassAlgebra
import Mathlib.Tactic

/-! An orthogonal collection of isometric frames gives one coordinate
basis. The complementary frame is kept explicitly, so the final
rank-class algebra is unital on the original matrix space. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTAssemblyFrames

open Matrix Finset Round CenterBlockTwirl
open scoped Matrix.Norms.Frobenius BigOperators

variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J] [DecidableEq J]
variable (R : J → Type) [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
local notation "M" => Matrix d d ℂ
local notation "I" => (Σ j, R j)

def assemble (V : ∀ j, Matrix d (R j) ℂ) : Matrix d I ℂ :=
  Matrix.of fun a j => V j.1 a j.2

omit [Fintype d] [DecidableEq d] [DecidableEq J] [∀ j, DecidableEq (R j)] in
theorem assemble_cogram (V : ∀ j, Matrix d (R j) ℂ) :
    assemble R V * (assemble R V)ᴴ = ∑ j, V j * (V j)ᴴ := by
  ext a b
  change ∑ j : I, V j.1 a j.2 * star (V j.1 b j.2) =
    (∑ j, V j * (V j)ᴴ) a b
  rw [Fintype.sum_sigma, Matrix.sum_apply]
  rfl

omit [DecidableEq d] [Fintype J] [∀ j, Fintype (R j)] in
theorem assemble_gram (V : ∀ j, Matrix d (R j) ℂ)
    (hV : ∀ j, (V j)ᴴ * V j = 1)
    (hO : ∀ i j, i ≠ j → (V i)ᴴ * V j = 0) :
    (assemble R V)ᴴ * assemble R V = 1 := by
  ext i j
  obtain ⟨i, a⟩ := i
  obtain ⟨j, b⟩ := j
  by_cases h : i = j
  · subst j
    have eq₁ : ((assemble R V)ᴴ * assemble R V) ⟨i, a⟩ ⟨i, b⟩ =
        ((V i)ᴴ * V i) a b := rfl
    rw [eq₁, hV]
    simp only [Matrix.one_apply, Sigma.mk.injEq, heq_eq_eq, true_and]
  · have eq₁ : ((assemble R V)ᴴ * assemble R V) ⟨i, a⟩ ⟨j, b⟩ =
        ((V i)ᴴ * V j) a b := rfl
    have h' : (⟨i, a⟩ : I) ≠ ⟨j, b⟩ := fun he => h (congrArg Sigma.fst he)
    rw [eq₁, hO _ _ h, Matrix.zero_apply, Matrix.one_apply, ite_eq_right h']

omit [DecidableEq d] [Fintype J] [DecidableEq J] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)] in
theorem gram_orthogonal_of_supported (V : ∀ j, Matrix d (R j) ℂ) (Q : J → M)
    (hQ : ∀ j, (Q j).IsHermitian) (hS : ∀ j, Q j * V j = V j)
    (hO : ∀ i j, i ≠ j → Q i * Q j = 0) :
    ∀ i j, i ≠ j → (V i)ᴴ * V j = 0 := by
  intro i j hij
  have hR : (V i)ᴴ * Q i = (V i)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, (hQ i).eq] using congrArg Matrix.conjTranspose (hS i)
  calc
    _ = ((V i)ᴴ * Q i) * (Q j * V j) := by rw [hR, hS j]
    _ = (V i)ᴴ * (Q i * Q j) * V j := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hO i j hij, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq d] [Fintype J] [DecidableEq J] [∀ j, DecidableEq (R j)] in
theorem frame_commutes_with_foreign (V : ∀ j, Matrix d (R j) ℂ) (Q : J → M)
    (hS : ∀ j, Q j * V j = V j)
    (hO : ∀ i j, i ≠ j → Q i * Q j = 0) (i j : J) (hij : i ≠ j) :
    Q i * (V j * (V j)ᴴ) = 0 := by
  rw [← Matrix.mul_assoc, ← hS j, ← Matrix.mul_assoc, hO i j hij, Matrix.zero_mul, Matrix.zero_mul]

end Papers.LowTotalDegree.BCSHalting.ALTAssemblyFrames
