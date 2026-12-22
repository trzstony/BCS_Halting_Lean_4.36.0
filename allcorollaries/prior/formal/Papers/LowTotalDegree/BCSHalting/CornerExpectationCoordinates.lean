module
public import Papers.LowTotalDegree.BCSHalting.CornerCoefficientTestLift
public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationTransport
public import Papers.LowTotalDegree.BCSHalting.BlockDiagonalGap
public import Papers.LowTotalDegree.BCSHalting.ALTContractionLift
import Mathlib.Tactic

/-! Linear order-preserving coordinates on the literal selected corner.
The ambient trace expectation restricts to the corner whenever its
unit belongs to the ambient rank algebra. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CornerExpectationCoordinates

open Matrix CornerCoefficientTestLift CornerBasisTransfer CornerCoordinateMatrix CornerTraceScaling
open CoordinateCornerUnitary CenterRankExpectation CenterRankClassAlgebra
open BlockDiagonalGap ALTContractionLift ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {m J : Type} [Fintype m] [DecidableEq m] [Fintype J] [DecidableEq J]
variable {Q : Matrix m m ℂ} (B : CornerCoordinates Q)
local notation "M" => Matrix m m ℂ
local notation "D" => Fin (rank B)
local notation "N" => Matrix D D ℂ

def inflateLinear : N →ₗ[ℂ] M where
  toFun := inflate B
  map_add' X Y := by simp [inflate, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [inflate]

def up : N →ₗ[ℂ] M := (action B).symm.toAlgEquiv.toLinearMap.comp (inflateLinear B)

theorem up_apply (X : N) : up B X = (action B).symm (inflate B X) := rfl

theorem up_support (X : N) : Q * up B X = up B X ∧ up B X * Q = up B X := by
  constructor
  · apply (action B).injective
    rw [map_mul]
    change action B Q * action B (up B X) = action B (up B X)
    rw [up_apply, StarAlgEquiv.apply_symm_apply, action_coord,
      ← inflate_one, ← inflate_mul, one_mul]
  · apply (action B).injective
    rw [map_mul]
    change action B (up B X) * action B Q = action B (up B X)
    rw [up_apply, StarAlgEquiv.apply_symm_apply, action_coord,
      ← inflate_one, ← inflate_mul, mul_one]

theorem coords_up (X : N) : coords B (up B X) = X :=
  coords_action_symm_inflate B X

def sandwich (X : M) : N := (insertion B)ᴴ * action B X * insertion B

theorem sandwich_coords (X : M) : sandwich B X = coords B X := by
  ext i j
  simp only [sandwich, Matrix.mul_apply, insertion_adjoint_apply, insertion, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

def down : M →ₗ[ℂ] N where
  toFun := sandwich B
  map_add' X Y := by simp [sandwich, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [sandwich, map_smul]

theorem down_apply (X : M) : down B X = coords B X := sandwich_coords B X

theorem down_star (X : M) : down B Xᴴ = (down B X)ᴴ := by
  change sandwich B Xᴴ = (sandwich B X)ᴴ
  simp only [sandwich, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← star_eq_conjTranspose, map_star, star_eq_conjTranspose]

theorem down_one : down B 1 = 1 := by
  change sandwich B 1 = 1
  rw [sandwich, map_one, Matrix.mul_one, insertion_gram]

theorem down_pos {X : M} (hX : X.PosSemidef) : (down B X).PosSemidef := by
  change (sandwich B X).PosSemidef
  apply PosSemidef.conjTranspose_mul_mul_same
  simpa only [action, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
    star_eq_conjTranspose, conjTranspose_conjTranspose] using
    hX.conjTranspose_mul_mul_same (B.W : M)

theorem down_mul (X Y : M) (hX : X * Q = X) :
    down B (X * Y) = down B X * down B Y := by
  simp only [down_apply, coords_mul B X Y hX]

theorem down_inj_of_support {X : M} (hl : Q * X = X) (hr : X * Q = X)
    (h0 : down B X = 0) : X = 0 := by
  have hn := coords_norm B X hl hr
  rw [← down_apply, h0, norm_zero, zero_div] at hn
  have ht : 0 < Q.trace.re := by
    have hre : (action B Q).trace.re = Q.trace.re :=
      congrArg Complex.re (Matrix.trace_map (action B).toAlgEquiv Q)
    rw [action_coord, trace_coordProj] at hre
    rw [← hre]
    have := B.nonempty
    positivity
  exact norm_eq_zero.mp ((div_eq_iff (Real.sqrt_pos.mpr ht).ne').mp hn.symm |>.trans (zero_mul _))

theorem up_down (X : M) (hl : Q * X = X) (hr : X * Q = X) : up B (down B X) = X := by
  apply sub_eq_zero.mp
  have hY := up_support B (down B X)
  apply down_inj_of_support B
  · rw [Matrix.mul_sub, hY.1, hl]
  · rw [Matrix.sub_mul, hY.2, hr]
  · rw [map_sub, down_apply B (up B (down B X)), coords_up, sub_self]

include B in
theorem cut_positive : Q.PosSemidef := by
  apply pos_of_action_pos B
  rw [action_coord]
  apply Matrix.PosSemidef.diagonal
  intro i
  by_cases h : B.mask i <;> simp [h]

include B in
theorem cut_hermitian : Q.IsHermitian := (cut_positive B).isHermitian

include B in
theorem cut_complement : (1 - Q).PosSemidef := by
  apply pos_of_action_pos B
  rw [map_sub, map_one, action_coord]
  rw [show 1 - coordProj B.mask = Matrix.diagonal (fun i =>
      if B.mask i then (0 : ℂ) else 1) by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases h : B.mask i <;> simp [coordProj, h]
    · simp [coordProj, hij]]
  apply Matrix.PosSemidef.diagonal
  intro i
  by_cases h : B.mask i <;> simp [h]

variable (n r : J → ℕ) [∀ j, NeZero (r j)]
variable (e : Matrix (Σ j : J, Fin (n j) × Fin (r j))
  (Σ j : J, Fin (n j) × Fin (r j)) ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ)
variable (hQ : Q ∈ rankAlgebra n r e)

def cutExpectation : N →ₗ[ℂ] N :=
  (down B).comp ((ambient n r e).comp (up B))

omit [∀ j, NeZero (r j)] in
theorem cut_apply (X : N) : cutExpectation B n r e X = down B (ambient n r e (up B X)) := rfl

omit [∀ j, NeZero (r j)] in
theorem ambient_left (Y X : M) (hY : Y ∈ rankAlgebra n r e) :
    ambient n r e (Y * X) = Y * ambient n r e X := by
  obtain ⟨Y, rfl⟩ := (in_rankAlgebra n r e _).1 hY
  simp only [ambient_apply, CenterBlockRealTwirl.transported, map_mul,
    StarAlgEquiv.symm_apply_apply]
  rw [embed_mul_E]
  exact map_mul e _ _

include hQ in
omit [∀ j, NeZero (r j)] in
theorem expect_support (X : N) :
    Q * ambient n r e (up B X) = ambient n r e (up B X) ∧
      ambient n r e (up B X) * Q = ambient n r e (up B X) := by
  rw [← ambient_left n r e Q _ hQ, ← ambient_right_support n r e Q _ hQ,
    (up_support B X).1, (up_support B X).2]
  exact ⟨rfl, rfl⟩

include hQ in
omit [∀ j, NeZero (r j)] in
theorem cut_mem (X : N) :
    up B (cutExpectation B n r e X) ∈ rankAlgebra n r e := by
  rw [cut_apply, up_down B _ (expect_support B n r e hQ X).1 (expect_support B n r e hQ X).2]
  exact ambient_mem n r e _

include hQ in
theorem cut_fix (X : N) :
    cutExpectation B n r e X = X ↔ up B X ∈ rankAlgebra n r e := by
  constructor
  · intro h
    rw [← h]
    exact cut_mem B n r e hQ X
  · intro h
    rw [cut_apply, ambient_fix n r e _ h, down_apply, coords_up]

include hQ in
theorem cut_idem (X : N) :
    cutExpectation B n r e (cutExpectation B n r e X) = cutExpectation B n r e X :=
  (cut_fix B n r e hQ _).2 (cut_mem B n r e hQ X)

include hQ in
theorem cut_contraction (X : N) (hX : Contraction X) :
    Contraction (cutExpectation B n r e X) := by
  let A := ambient n r e (up B X)
  let ht : PrecisionColumnLocal.Test Q := of_contraction B X hX (opposite_contraction X hX)
  have hc : (1 - (up B X)ᴴ * up B X).PosSemidef := by
    have hg : (Q - (up B X)ᴴ * up B X).PosSemidef := ht.gram
    exact (show (Q - (up B X)ᴴ * up B X) + (1 - Q) = 1 - (up B X)ᴴ * up B X by abel) ▸
      hg.add (cut_complement B)
  have hA := ambient_contraction n r e _ hc
  have hR := (expect_support B n r e hQ X).2
  have hL := (expect_support B n r e hQ X).1
  have hL' : Aᴴ * Q = Aᴴ := by
    have e := congrArg Matrix.conjTranspose hL
    simpa only [conjTranspose_mul, (cut_hermitian B).eq] using e
  have hp := down_pos B hA
  change (1 - (down B A)ᴴ * down B A).PosSemidef
  rwa [map_sub, down_one, down_mul B _ _ hL', down_star] at hp

end Papers.LowTotalDegree.BCSHalting.CornerExpectationCoordinates
