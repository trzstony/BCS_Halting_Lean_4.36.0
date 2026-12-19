module
public import Papers.LowTotalDegree.BCSHalting.CornerBasisTransfer
public import Papers.LowTotalDegree.BCSHalting.CornerLocalConjugation
import Mathlib.Tactic

/-! Supported corner matrices, not only unitary words, transfer to the
rank-sized coordinate algebra with the exact normalized trace metric. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CornerCoordinateMatrix
open Matrix CornerBasisTransfer CornerTraceScaling CornerWordTransport
open CoordinateCornerUnitary
local notation "cm" => CornerLocalConjugation.comm
open scoped Matrix.Norms.Frobenius
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable {Q : Matrix n n ℂ} (B : CornerCoordinates (n := n) Q)

def coords (X : M) : Matrix (Fin (rank B)) (Fin (rank B)) ℂ :=
  Matrix.reindex (Fintype.equivFin (Support B.mask)) (Fintype.equivFin (Support B.mask))
    (reduced B.mask (action B X))

theorem action_coord : action B Q = coordProj B.mask := B.coord

theorem coords_sub (X Y : M) : coords B (X - Y) = coords B X - coords B Y := by
  unfold coords
  rw [map_sub]
  rfl

theorem coords_mul (X Y : M) (hX : X * Q = X) :
    coords B (X * Y) = coords B X * coords B Y := by
  let e := Fintype.equivFin (Support B.mask)
  have he : action B X * coordProj B.mask = action B X := by
    rw [← action_coord B, ← map_mul, hX]
  unfold coords
  rw [map_mul, reduced_mul _ _ _ he]
  exact map_mul (Matrix.reindexRingEquiv ℂ e) _ _

theorem coords_scalar (a : ℂ) (X : M) : coords B (a • X) = a • coords B X := by
  unfold coords
  rw [map_smul]
  rfl

theorem coords_cut : coords B Q = 1 := by
  unfold coords
  rw [action_coord B, reduced_coordProj]
  exact map_one (Matrix.reindexRingEquiv ℂ (Fintype.equivFin (Support B.mask)))

theorem coords_unitary (V : CornerUnitary Q) :
    coords B V.val = (cornerUnitary B V).val := rfl

theorem coords_norm_sq (X : M) (hl : Q * X = X) (hr : X * Q = X) :
    ‖coords B X‖ ^ 2 / (rank B : ℝ) = ‖X‖ ^ 2 / Q.trace.re := by
  have hs := B.scale X hl hr
  have hn := reindex_frobenius_sq (Fintype.equivFin (Support B.mask)) (reduced B.mask (action B X))
  change ‖coords B X‖ ^ 2 = _ at hn
  change ‖X‖ ^ 2 / (Fintype.card n : ℝ) = Q.trace.re / (Fintype.card n : ℝ) *
    (‖reduced B.mask (action B X)‖ ^ 2 / (rank B : ℝ)) at hs
  rw [← hn] at hs
  have : Nonempty n := ⟨(Classical.choice B.nonempty).val⟩
  have hn' : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have ht : Q.trace.re ≠ 0 := by
    have htr : (action B Q).trace.re = Q.trace.re := by
      unfold action
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        show star ((star B.W : unitary M) : M) * ((star B.W : unitary M) : M) = 1 from
          Unitary.coe_star_mul_self (star B.W), one_mul]
    rw [action_coord B, trace_coordProj] at htr
    have := B.nonempty
    rw [← htr]
    positivity
  apply (eq_div_iff ht).mpr
  rw [mul_comm]
  calc
    _ = (Q.trace.re / (Fintype.card n : ℝ) * (‖coords B X‖ ^ 2 / (rank B : ℝ))) *
        Fintype.card n := by field_simp
    _ = _ := by rw [← hs, div_mul_cancel₀ _ hn']

theorem coords_norm (X : M) (hl : Q * X = X) (hr : X * Q = X) :
    ‖coords B X‖ / Real.sqrt (rank B : ℝ) = ‖X‖ / Real.sqrt Q.trace.re := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have htr : (action B Q).trace.re = Q.trace.re := by
    unfold action
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show star ((star B.W : unitary M) : M) * ((star B.W : unitary M) : M) = 1 from
        Unitary.coe_star_mul_self (star B.W), one_mul]
  rw [action_coord B, trace_coordProj] at htr
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ (rank B : ℝ)),
    Real.sq_sqrt (by rw [← htr]; positivity)]
  exact coords_norm_sq B X hl hr

theorem coords_comm (X : M) (hr : X * Q = X) (V : CornerUnitary Q) :
    coords B (cm V.val X) =
      cm (cornerUnitary B V).val (coords B X) := by
  simp only [CornerLocalConjugation.comm, coords_sub, coords_mul B _ _ V.right,
    coords_mul B _ _ hr, coords_unitary]

theorem coords_comm_norm (X : M) (hl : Q * X = X) (hr : X * Q = X) (V : CornerUnitary Q) :
    ‖cm (cornerUnitary B V).val (coords B X)‖ / Real.sqrt (rank B : ℝ) =
      ‖cm V.val X‖ / Real.sqrt Q.trace.re := by
  rw [← coords_comm B X hr V]
  apply coords_norm B
  · unfold CornerLocalConjugation.comm
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, V.left, ← Matrix.mul_assoc, hl]
  · unfold CornerLocalConjugation.comm
    rw [Matrix.sub_mul, Matrix.mul_assoc, hr, Matrix.mul_assoc, V.right]

end Papers.LowTotalDegree.BCSHalting.CornerCoordinateMatrix
