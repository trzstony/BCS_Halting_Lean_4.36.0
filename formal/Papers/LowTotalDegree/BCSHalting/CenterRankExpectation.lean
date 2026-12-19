module

public import Papers.LowTotalDegree.BCSHalting.CenterBlockTwirl
public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Tactic

/-! The coordinate trace expectation onto the rank-class algebra.
It retains the diagonal blocks and takes normalized partial traces
over the corresponding multiplicity factors. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankExpectation
open Matrix Finset CenterBlockTwirl Cslib.Quantum
open scoped BigOperators Kronecker

variable {J : Type} [Fintype J] [DecidableEq J]
variable (n r : J → ℕ)
local notation "IX" => (Σ j, Fin (n j) × Fin (r j))
local notation "BlockM" j => Matrix (Fin (n j) × Fin (r j)) (Fin (n j) × Fin (r j)) ℂ
local notation "B" j => Matrix (Fin (n j)) (Fin (n j)) ℂ
local notation "D" => Matrix IX IX ℂ

def block (X : D) (j : J) : BlockM j := X.submatrix (fun x => ⟨j, x⟩) (fun x => ⟨j, x⟩)

theorem block_embed (X : ∀ j, B j) (j : J) :
    block n r (embed n r X) j = amplify (R := Fin (r j)) (X j) := by
  ext p q
  simp only [block, submatrix_apply, embed_apply, blockDiagonal'_apply_eq]

omit [DecidableEq J] in
theorem trace_blocks (X : D) : X.trace = ∑ j, (block n r X j).trace := by
  change ∑ i : IX, X i i = _
  rw [Fintype.sum_sigma]
  rfl

theorem block_embed_mul (Y : ∀ j, B j) (X : D) (j : J) :
    block n r (embed n r Y * X) j = amplify (R := Fin (r j)) (Y j) * block n r X j := by
  ext p q
  change ∑ x : IX, embed n r Y ⟨j, p⟩ x * X x ⟨j, q⟩ = _
  rw [Fintype.sum_sigma, sum_eq_single j]
  · simp only [embed_apply, blockDiagonal'_apply_eq, Matrix.mul_apply, block, submatrix_apply]
  · intro k _ hk
    apply sum_eq_zero
    intro x _
    rw [embed_apply, blockDiagonal'_apply_ne _ _ _ (Ne.symm hk), zero_mul]
  · simp

omit [DecidableEq J] [Fintype J] in
theorem block_star (X : D) (j : J) : block n r Xᴴ j = (block n r X j)ᴴ := rfl

theorem block_mul_embed (Y : ∀ j, B j) (X : D) (j : J) :
    block n r (X * embed n r Y) j = block n r X j * amplify (R := Fin (r j)) (Y j) := by
  have ha := congrArg Matrix.conjTranspose (block_embed_mul n r (fun k => (Y k)ᴴ) Xᴴ j)
  rw [embed_star, ← Matrix.conjTranspose_mul, ← block_star, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, amplify_star, Matrix.conjTranspose_conjTranspose,
    ← block_star, Matrix.conjTranspose_conjTranspose] at ha
  exact ha

theorem trace_embed_mul (Y : ∀ j, B j) (X : D) :
    (embed n r Y * X).trace = ∑ j, (Y j * partialTraceRight (block n r X j)).trace := by
  rw [trace_blocks]
  apply sum_congr rfl
  intro j _
  rw [block_embed_mul]
  exact trace_kronecker_one_mul (Y j) (block n r X j)

def partialMean (X : D) (j : J) : B j :=
  ((r j : ℂ)⁻¹) • partialTraceRight (block n r X j)

def E (X : D) : D := embed n r (partialMean n r X)

variable [∀ j, NeZero (r j)]

theorem mean_embed (Y : ∀ j, B j) (j : J) :
    partialMean n r (embed n r Y) j = Y j := by
  rw [partialMean, block_embed]
  change ((r j : ℂ)⁻¹) •
    partialTraceRight (Y j ⊗ₖ (1 : Matrix (Fin (r j)) (Fin (r j)) ℂ)) = _
  rw [partialTraceRight_kronecker, Matrix.trace_one, Fintype.card_fin, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne (r j))), one_smul]

theorem E_embed (Y : ∀ j, B j) : E n r (embed n r Y) = embed n r Y := by
  unfold E
  congr 1
  funext j
  exact mean_embed n r Y j

theorem E_idem (X : D) : E n r (E n r X) = E n r X :=
  E_embed n r (partialMean n r X)

theorem E_trace_pair (Y : ∀ j, B j) (X : D) :
    (embed n r Y * E n r X).trace = (embed n r Y * X).trace := by
  simp only [trace_embed_mul]
  apply sum_congr rfl
  intro j _
  have he : partialTraceRight (block n r (E n r X) j) =
      partialTraceRight (block n r X j) := by
    rw [E, block_embed]
    change partialTraceRight (partialMean n r X j ⊗ₖ (1 : Matrix (Fin (r j)) (Fin (r j)) ℂ)) = _
    rw [partialTraceRight_kronecker, Matrix.trace_one, Fintype.card_fin, partialMean, smul_smul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne (r j))), one_smul]
  rw [he]

theorem E_trace_orthogonal (Y : ∀ j, B j) (X : D) :
    (((embed n r Y)ᴴ) * (X - E n r X)).trace = 0 := by
  rw [← embed_star, Matrix.mul_sub, Matrix.trace_sub, E_trace_pair, sub_self]

omit [∀ j, NeZero (r j)] in
theorem E_mul_embed (Y : ∀ j, B j) (X : D) :
    E n r (X * embed n r Y) = E n r X * embed n r Y := by
  unfold E
  rw [← map_mul]
  congr 1
  funext j
  change partialMean n r (X * embed n r Y) j = partialMean n r X j * Y j
  rw [partialMean, partialMean, block_mul_embed, smul_mul_assoc]
  congr 1
  exact partialTraceRight_mul_kronecker_one (Y j) (block n r X j)

omit [∀ j, NeZero (r j)] in
theorem embed_mul_E (Y : ∀ j, B j) (X : D) :
    E n r (embed n r Y * X) = embed n r Y * E n r X := by
  unfold E
  rw [← map_mul]
  congr 1
  funext j
  change partialMean n r (embed n r Y * X) j = Y j * partialMean n r X j
  rw [partialMean, partialMean, block_embed_mul, mul_smul_comm]
  congr 1
  exact partialTraceRight_kronecker_one_mul (Y j) (block n r X j)

omit [∀ j, NeZero (r j)] in
def Elinear : D →ₗ[ℂ] D where
  toFun := E n r
  map_add' X Y := by
    unfold E
    rw [← map_add]
    congr 1
    funext j
    change partialMean n r (X + Y) j = partialMean n r X j + partialMean n r Y j
    have hb : block n r (X + Y) j = block n r X j + block n r Y j := rfl
    simp only [partialMean, hb, partialTraceRight_add, smul_add]
  map_smul' c X := by
    have he : ∀ (d : ℂ) (Y : ∀ j, B j), embed n r (d • Y) = d • embed n r Y := by
      intro d Y
      simp only [embed_apply, ← blockDiagonal'_smul]
      congr 1
      funext j
      change (d • Y j) ⊗ₖ (1 : Matrix (Fin (r j)) (Fin (r j)) ℂ) =
        d • (Y j ⊗ₖ (1 : Matrix (Fin (r j)) (Fin (r j)) ℂ))
      exact smul_kronecker _ _ _
    change E n r (c • X) = c • E n r X
    unfold E
    rw [← he]
    congr 1
    funext j
    change partialMean n r (c • X) j = c • partialMean n r X j
    have hb : block n r (c • X) j = c • block n r X j := rfl
    simp only [partialMean, hb, partialTraceRight_smul, smul_smul, mul_comm c]

open scoped Matrix.Norms.Frobenius in
theorem E_nearest (Y : ∀ j, B j) (X : D) :
    ‖X - E n r X‖ ^ 2 + ‖E n r X - embed n r Y‖ ^ 2 =
      ‖X - embed n r Y‖ ^ 2 := by
  have hY := congrArg Complex.re (E_trace_pair n r (fun j => (Y j)ᴴ) X)
  rw [embed_star] at hY
  have hE := congrArg Complex.re (E_trace_pair n r (fun j => (partialMean n r X j)ᴴ) X)
  rw [embed_star] at hE
  change (Matrix.trace ((E n r X)ᴴ * E n r X)).re =
    (Matrix.trace ((E n r X)ᴴ * X)).re at hE
  rw [← PolarCornerError.norm_sq_gram] at hE
  rw [PolarCornerError.square_difference, PolarCornerError.square_difference,
    PolarCornerError.square_difference, hY, ← hE]
  ring

end Papers.LowTotalDegree.BCSHalting.CenterRankExpectation
