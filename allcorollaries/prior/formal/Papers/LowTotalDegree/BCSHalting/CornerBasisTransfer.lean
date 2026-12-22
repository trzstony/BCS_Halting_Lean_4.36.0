module
public import Papers.LowTotalDegree.BCSHalting.CoordinateCornerUnitary
import Mathlib.Tactic

/-! Actual corner words evaluated on a rank-sized matrix space agree
with the supported ambient operators, with exact trace scaling. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CornerBasisTransfer
open Matrix CornerTraceScaling CornerWordTransport SlofstraSixRows
open scoped Matrix.Norms.Frobenius
variable {n A : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

structure CornerCoordinates (Q : M) where
  W : unitary M
  mask : n → Bool
  nonempty : Nonempty (CoordinateCornerUnitary.Support mask)
  coord : (Unitary.conjStarAlgAut ℂ M (star W)) Q = coordProj mask
  scale : ∀ X : M, Q * X = X → X * Q = X →
    ‖X‖ ^ 2 / (Fintype.card n : ℝ) =
      (Q.trace.re / (Fintype.card n : ℝ)) *
      (‖reduced mask ((Unitary.conjStarAlgAut ℂ M (star W)) X)‖ ^ 2 /
        (Fintype.card (CoordinateCornerUnitary.Support mask) : ℝ))

theorem exists_basis (Q : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hne : Q ≠ 0) :
    Nonempty (CornerCoordinates (n := n) Q) := by
  obtain ⟨W, b, hne', hb, hs⟩ := projection_corner_normalization Q hQ hQQ hne
  exact ⟨⟨W, b, hne', hb, hs⟩⟩

variable {Q : Matrix n n ℂ} (B : CornerCoordinates (n := n) Q)
abbrev rank (B : CornerCoordinates (n := n) Q) : ℕ :=
  Fintype.card (CoordinateCornerUnitary.Support B.mask)
noncomputable def action (B : CornerCoordinates (n := n) Q) : M ≃⋆ₐ[ℂ] M :=
  Unitary.conjStarAlgAut ℂ M (star B.W)

def transport (V : CornerUnitary Q) : CornerUnitary (coordProj B.mask) where
  val := action B V.val
  left := by
    rw [← B.coord]
    exact (map_mul (action B) Q V.val).symm.trans (congrArg (action B) V.left)
  right := by
    rw [← B.coord]
    exact (map_mul (action B) V.val Q).symm.trans (congrArg (action B) V.right)
  gram := by
    change star (action B V.val) * action B V.val = _
    rw [← map_star, ← map_mul]
    have he : star V.val * V.val = Q := V.gram
    rw [he]
    exact B.coord
  cogram := by
    change action B V.val * star (action B V.val) = _
    rw [← map_star, ← map_mul]
    have he : V.val * star V.val = Q := V.cogram
    rw [he]
    exact B.coord

noncomputable def cornerUnitary (V : CornerUnitary Q) :
    unitary (Matrix (Fin (Fintype.card (CoordinateCornerUnitary.Support B.mask)))
      (Fin (Fintype.card (CoordinateCornerUnitary.Support B.mask))) ℂ) :=
  CoordinateCornerUnitary.resize B.mask (transport B V)

theorem unitary_product (V W : CornerUnitary Q) :
    cornerUnitary B (product V W) = cornerUnitary B V * cornerUnitary B W := by
  have ext_val (X Y : CornerUnitary (coordProj B.mask)) (he : X.val = Y.val) : X = Y := by
    cases X
    cases Y
    cases he
    rfl
  have h : transport B (product V W) = product (transport B V) (transport B W) :=
    ext_val _ _ (map_mul (action B) _ _)
  rw [cornerUnitary, h, CoordinateCornerUnitary.resize_mul]
  rfl

theorem unitary_identity (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    cornerUnitary B (identity Q hQ hQQ) = 1 := by
  apply Subtype.ext
  let e := Fintype.equivFin (CoordinateCornerUnitary.Support B.mask)
  change Matrix.reindex e e (reduced B.mask (action B Q)) = 1
  unfold action
  rw [B.coord, CoordinateCornerUnitary.reduced_coordProj]
  exact map_one (Matrix.reindexRingEquiv ℂ (Fintype.equivFin _))

theorem unitary_word (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (V : A → CornerUnitary Q) (w : List A) :
    cornerUnitary B (word hQ hQQ V w) = (w.map (fun a => cornerUnitary B (V a))).prod := by
  induction w with
  | nil => exact unitary_identity B hQ hQQ
  | cons a w ih =>
    change cornerUnitary B (product (V a) (word hQ hQQ V w)) =
      cornerUnitary B (V a) * (w.map (fun a => cornerUnitary B (V a))).prod
    rw [unitary_product, ih]

set_option maxHeartbeats 600000 in
-- The coordinate and reindexed Frobenius norms have equivalent, dependent index types.
theorem mass_distance (V W : CornerUnitary Q) :
    (Q.trace.re / (Fintype.card n : ℝ)) * hsDistance (cornerUnitary B V) (cornerUnitary B W) ^ 2 =
      ‖V.val - W.val‖ ^ 2 / (Fintype.card n : ℝ) := by
  have hl : Q * (V.val - W.val) = V.val - W.val := by rw [Matrix.mul_sub, V.left, W.left]
  have hr : (V.val - W.val) * Q = V.val - W.val := by rw [Matrix.sub_mul, V.right, W.right]
  have hs := B.scale _ hl hr
  have hn : ‖(cornerUnitary B V).val - (cornerUnitary B W).val‖ ^ 2 =
      ‖reduced B.mask (action B (V.val - W.val))‖ ^ 2 := by
    rw [cornerUnitary, cornerUnitary, CoordinateCornerUnitary.resize_val,
      CoordinateCornerUnitary.resize_val, map_sub]
    let e := Fintype.equivFin (CoordinateCornerUnitary.Support B.mask)
    have hSub : Matrix.reindex e e (reduced B.mask (action B V.val)) -
        Matrix.reindex e e (reduced B.mask (action B W.val)) =
          Matrix.reindex e e (reduced B.mask (action B V.val - action B W.val)) := rfl
    change ‖Matrix.reindex e e (reduced B.mask (action B V.val)) -
      Matrix.reindex e e (reduced B.mask (action B W.val))‖ ^ 2 = _
    rw [hSub]
    exact CoordinateCornerUnitary.reindex_frobenius_sq e _
  unfold hsDistance
  rw [div_pow, Fintype.card_fin, Real.sq_sqrt (by positivity), hn]
  exact hs.symm

end Papers.LowTotalDegree.BCSHalting.CornerBasisTransfer
