module

public import Papers.LowTotalDegree.BCSHalting.CenterScalarTwirl
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic

/-! Explicit finite twirl of a block-diagonal full matrix algebra
with arbitrary multiplicities. The unitaries are in the algebra,
and the result is its exact center expectation on internal matrices. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterBlockTwirl
open Matrix Finset CenterSpectralContraction CenterScalarTwirl
open scoped BigOperators Kronecker

section Mean
variable {J R : Type} {S : J → Type} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (S j)] [∀ j, Nonempty (S j)] [AddCommMonoid R] [Module ℚ≥0 R]

theorem expect_piAt (j : J) (f : S j → R) :
    (𝔼 s : ∀ j, S j, f (s j)) = 𝔼 x : S j, f x := by
  let e := Equiv.piSplitAt j S
  exact (Fintype.expect_equiv e _ (fun p => f p.1) (fun _ => rfl)).trans
    (Fintype.expect_comp_fst f)

end Mean

section Amplify
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
local notation "X" => Matrix I I ℂ
local notation "Y" => Matrix (I × R) (I × R) ℂ

def amplify : X →+* Y where
  toFun A := A ⊗ₖ (1 : Matrix R R ℂ)
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' A B := add_kronecker A B _
  map_mul' A B := by rw [← mul_kronecker_mul, mul_one]

theorem amplify_star (A : X) :
    amplify (R := R) Aᴴ = (amplify A)ᴴ := by
  change Aᴴ ⊗ₖ (1 : Matrix R R ℂ) = (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ
  rw [conjTranspose_kronecker, conjTranspose_one]

end Amplify

variable {J : Type} [Fintype J] [DecidableEq J]
variable (n r : J → ℕ)
local notation "IX" => (Σ j, Fin (n j) × Fin (r j))
local notation "B" j => Matrix (Fin (n j)) (Fin (n j)) ℂ
local notation "M" => Matrix IX IX ℂ

def embed : (∀ j, B j) →+* M :=
  (blockDiagonal'RingHom (fun j : J => Fin (n j) × Fin (r j)) ℂ).comp
    (RingHom.pi fun j => (amplify (I := Fin (n j)) (R := Fin (r j))).comp
      (Pi.evalRingHom (fun j => B j) j))

theorem embed_apply (X : ∀ j, B j) :
    embed n r X = blockDiagonal' (fun j => amplify (R := Fin (r j)) (X j)) := rfl

theorem embed_star (X : ∀ j, B j) :
    embed n r (fun j => (X j)ᴴ) = (embed n r X)ᴴ := by
  simp only [embed_apply, blockDiagonal'_conjTranspose, amplify_star]

def embedLinear : (∀ j, B j) →ₗ[ℚ≥0] M where
  __ := (embed n r).toAddMonoidHom
  map_smul' c X := by
    change embed n r (c • X) = c • embed n r X
    simp only [embed_apply, ← blockDiagonal'_smul]
    congr 1
    funext j
    change (c • X j) ⊗ₖ (1 : Matrix (Fin (r j)) (Fin (r j)) ℂ) =
      c • (X j ⊗ₖ (1 : Matrix (Fin (r j)) (Fin (r j)) ℂ))
    exact smul_kronecker _ _ _

def blockUnitary (U : ∀ j, unitary (B j)) : unitary M :=
  ⟨embed n r (fun j => (U j).val), Unitary.mem_iff.mpr <| by
    change (embed n r (fun j => (U j).val))ᴴ * embed n r (fun j => (U j).val) = 1 ∧
      embed n r (fun j => (U j).val) * (embed n r (fun j => (U j).val))ᴴ = 1
    rw [← embed_star, ← map_mul, ← map_mul, ← (embed n r).map_one]
    constructor <;> congr 1 <;> funext j
    · exact Unitary.coe_star_mul_self (U j)
    · exact Unitary.coe_mul_star_self (U j)⟩

theorem conjugate_embed (U : ∀ j, unitary (B j)) (X : ∀ j, B j) :
    conjugate (blockUnitary n r U) (embed n r X) =
      embed n r (fun j => conjugate (U j) (X j)) := by
  change embed n r (fun j => (U j).val) * embed n r X *
      (embed n r (fun j => (U j).val))ᴴ = _
  rw [← embed_star, ← map_mul, ← map_mul]
  rfl

variable [∀ j, NeZero (n j)]

def finiteTwist (s : ∀ j, Choice (n j)) : unitary M :=
  blockUnitary n r (fun j => twist (s j))

theorem block_twirl_expect (X : ∀ j, B j) :
    (𝔼 s : ∀ j, Choice (n j), conjugate (finiteTwist n r s) (embed n r X)) =
      embed n r (fun j => (((n j : ℂ)⁻¹ * Matrix.trace (X j))) • (1 : B j)) := by
  simp only [finiteTwist, conjugate_embed]
  let T := embedLinear n r
  change (𝔼 s : ∀ j, Choice (n j), T (fun j => conjugate (twist (s j)) (X j))) = _
  rw [← map_expect]
  change embed n r (𝔼 s : ∀ j, Choice (n j), fun j => conjugate (twist (s j)) (X j)) = _
  congr 1
  funext j
  let E := LinearMap.proj (R := ℚ≥0) (φ := fun j => B j) j
  change E (𝔼 s : ∀ j, Choice (n j), fun j => conjugate (twist (s j)) (X j)) = _
  rw [map_expect]
  change (𝔼 s : ∀ j, Choice (n j), conjugate (twist (s j)) (X j)) = _
  calc
    _ = (𝔼 z : Choice (n j), conjugate (twist z) (X j)) :=
      expect_piAt (S := fun k => Choice (n k)) j (fun z => conjugate (twist z) (X j))
    _ = _ := by
      rw [Finset.expect, card_univ, ← NNRat.cast_smul_eq_nnqsmul ℝ,
        NNRat.cast_inv, NNRat.cast_natCast]
      exact scalar_twirl (X j)

end Papers.LowTotalDegree.BCSHalting.CenterBlockTwirl
