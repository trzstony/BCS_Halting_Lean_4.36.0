module

public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectation
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! The trace-orthogonal expectation keeps the entire operator-norm ball.
This dimension-free fact is needed when the ranks vary in a tracial limit. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankExpectation
open Matrix CenterBlockTwirl Cslib.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {J : Type} [Fintype J] [DecidableEq J]
variable (n r : J → ℕ)
local notation "IX" => (Σ j, Fin (n j) × Fin (r j))
local notation "B" j => Matrix (Fin (n j)) (Fin (n j)) ℂ
local notation "D" => Matrix IX IX ℂ

theorem embed_pos (Y : ∀ j, B j) (hY : ∀ j, (Y j).PosSemidef) :
    (embed n r Y).PosSemidef := by
  have h (j : J) : ∃ Z : B j, Y j = Zᴴ * Z := by
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hY j).nonneg
  choose Z hZ using h
  have he : Y = fun j => (Z j)ᴴ * Z j := funext hZ
  rw [he, show (fun j => (Z j)ᴴ * Z j) = (fun j => (Z j)ᴴ) * Z from rfl,
    map_mul, embed_star]
  exact posSemidef_conjTranspose_mul_self _

theorem E_pos (X : D) (hX : X.PosSemidef) : (E n r X).PosSemidef := by
  apply embed_pos
  intro j
  have h := posSemidef_partialTraceRight (hX.submatrix (fun x : Fin (n j) × Fin (r j) => ⟨j, x⟩))
  have h' := h.smul (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (r j)))
  change (partialMean n r X j).PosSemidef
  rw [partialMean, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul]
  exact h'

theorem E_mono : Monotone (E n r) := by
  intro X Y h
  rw [Matrix.le_iff]
  change (Elinear n r Y - Elinear n r X).PosSemidef
  rw [← map_sub]
  exact E_pos n r _ (Matrix.le_iff.mp h)

theorem E_star (X : D) : E n r Xᴴ = (E n r X)ᴴ := by
  rw [E, E, ← embed_star]
  congr 1
  funext j
  ext a b
  simp [partialMean, Cslib.Quantum.partialTraceRight_apply, block]

variable [∀ j, NeZero (r j)]

theorem E_one : E n r (1 : D) = 1 := by
  rw [← (embed n r).map_one, E_embed]

/-- Kadison's inequality follows by taking the expectation of a squared residual. -/
theorem E_schwarz (X : D) : (E n r X)ᴴ * E n r X ≤ E n r (Xᴴ * X) := by
  let Z := E n r X
  have hpos := E_pos n r _ (posSemidef_conjTranspose_mul_self (X - Z))
  have h1 : E n r (Xᴴ * Z) = Zᴴ * Z := by
    change E n r (Xᴴ * embed n r (partialMean n r X)) = _
    rw [E_mul_embed, E_star]
    rfl
  have h2 : E n r (Zᴴ * X) = Zᴴ * Z := by
    change E n r ((embed n r (partialMean n r X))ᴴ * X) = _
    rw [← embed_star, embed_mul_E, embed_star]
    rfl
  have h3 : E n r (Zᴴ * Z) = Zᴴ * Z := by
    change E n r (Zᴴ * embed n r (partialMean n r X)) = _
    rw [E_mul_embed, ← E_star, E_idem, E_star]
    rfl
  have hs :
      E n r ((X - Z)ᴴ * (X - Z)) =
        E n r (Xᴴ * X) - (Zᴴ * Z) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    change Elinear n r (Xᴴ * X - Xᴴ * Z - (Zᴴ * X - Zᴴ * Z)) = _
    rw [map_sub, map_sub, map_sub]
    change E n r (Xᴴ * X) - E n r (Xᴴ * Z) -
      (E n r (Zᴴ * X) - E n r (Zᴴ * Z)) = _
    rw [h1, h2, h3, sub_self, sub_zero]
  exact Matrix.le_iff.mpr (hs ▸ hpos)

theorem E_contraction (X : D) : ‖E n r X‖ ≤ ‖X‖ := by
  have h0 : (0 : D) ≤ (E n r X)ᴴ * E n r X := (posSemidef_conjTranspose_mul_self _).nonneg
  have h1 : Xᴴ * X ≤ algebraMap ℝ D (‖X‖ ^ 2) :=
    CStarAlgebra.star_mul_le_algebraMap_norm_sq X
  have h2 : E n r (algebraMap ℝ D (‖X‖ ^ 2)) = algebraMap ℝ D (‖X‖ ^ 2) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
    change Elinear n r ((↑(‖X‖ ^ 2) : ℂ) • 1) = _
    rw [map_smul, show Elinear n r (1 : D) = 1 from E_one n r]
  have h3 := (E_schwarz n r X).trans ((E_mono n r h1).trans_eq h2)
  have h4 := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg ‖X‖) h0).mpr h3
  change ‖(E n r X)ᴴ * E n r X‖ ≤ _ at h4
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two] at h4
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h4

end Papers.LowTotalDegree.BCSHalting.CenterRankExpectation
