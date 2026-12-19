module

public import Papers.LowTotalDegree.BCSHalting.ElementaryTupleFixedGeometry
import Mathlib.Tactic

/-! Coordinate-subgroup instance of the full fixed-span angle argument.
The only quantitative external hypothesis is Kazhdan movement for the
actual complementary elementary block. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryCoordinateAngle

open CorrectedCodeMatrixAction ElementaryBlockColumns ElementaryBlockPermutations
  HilbertSubgroupProjection FixedSpanPermutationOrbit ElementaryTupleFixedGeometry
  FixedSpanAngleAveraging WeightedHilbertAngles UniformTupleCollisions
open scoped BigOperators InnerProductSpace

local notation "CC" => ElementaryTupleFixedGeometry.Complement

variable {I A K L H : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable [Fintype K] [Fintype L] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (U : elementary I A →* H ≃ₗᵢ[ℝ] H) (D : Set I)

structure DiagRoot where
  row : CC D
  col : CC D
  off : row ≠ col
  coeff : A

def DiagRoot.operator (g : DiagRoot (A := A) D) : elementary I A :=
  root g.row.val g.col.val (fun h => g.off (Subtype.ext h)) g.coeff

omit [CharP A 2] in
theorem DiagRoot.mem_diagonal (g : DiagRoot (A := A) D) : g.operator D ∈ diagonal D :=
  diagonal_root_mem _ g.row.property g.col.property g.coeff

/-- The external spectral input: a generator of the actual complementary
elementary block moves every vector orthogonal to that block's fixed space
by at least the stated fraction. A bound for any subset of these roots
suffices. -/
def KazhdanMovement (c : ℝ) [Fintype (CC D)] : Prop :=
  ∀ x ∈ (fixed U (diagonal D))ᗮ, ∃ g : DiagRoot (A := A) D,
    c / Real.sqrt (Fintype.card (CC D)) * ‖x‖ ≤ ‖U (g.operator D) x - x‖

variable [Fintype (CC D)] [Fintype (K ↪ CC D)] [Fintype (L ↪ CC D)]

/-- The average of all permutation transports of one coordinate-fixed
vector obeys the paper's sharp mean-norm estimate. -/
theorem orbit_mean_sq (f₀ : K ↪ CC D) (v : H) (hv : ‖v‖ ≤ 1)
    (hFixed : v ∈ fixed U (outside (tupleSpan D f₀)))
    (hOrtho : v ∈ (fixed U (outside D))ᗮ)
    (c : ℝ) (hc : 0 < c) (hm : 0 < (Fintype.card (CC D) : ℝ))
    (hKaz : KazhdanMovement U D c) :
    ‖tupleAverage (orbit (permAction U D) v f₀)‖ ^ 2 ≤
      (1 + 4 / c ^ 2) * (Fintype.card K : ℝ) ^ 2 / Fintype.card (CC D) := by
  classical
  let _ : Nonempty (K ↪ CC D) := ⟨f₀⟩
  let V := orbit (permAction U D) v f₀
  have hNorm (f : K ↪ CC D) : ‖V f‖ ≤ 1 := (orbit_norm _ _ _ _).le.trans hv
  have hInv (f : K ↪ CC D) : V f ∈ fixed U (outside (tupleSpan D f)) :=
    orbit_fixed U D f₀ f v hFixed
  have hAvgOrth : tupleAverage V ∈ (fixed U (outside D))ᗮ := by
    unfold tupleAverage average
    apply Submodule.sum_mem
    intro f _
    exact Submodule.smul_mem _ _ (orbit_orthogonal U D f₀ f v hOrtho)
  have hAvgDiag : expectation U (upper D) (tupleAverage V) ∈ (fixed U (diagonal D))ᗮ := by
    apply projected_orthogonal_of_normalizes U (upper D) (diagonal D)
      (diagonal_le_normalizer_upper D)
    rw [sup_comm, ← outside_eq_sup]
    exact hAvgOrth
  have hFixRoot (g : DiagRoot (A := A) D) (f : K ↪ CC D) (h : ∀ a, f a ≠ g.col) :
      U (g.operator D) (V f) = V f :=
    (mem_fixed U _ _).mp (hInv f) _ (root_outside_tuple D f g.row.val g.col _ h g.coeff)
  have hProj := projected_average_bound V hNorm (expectation U (upper D))
    (fun x => (fixed U (upper D)).norm_starProjection_apply_le x)
    (fun g : DiagRoot (A := A) D => (U (g.operator D)).toLinearIsometry) (fun g => g.col)
    (fun g x => expectation_normalizer U (upper D) (g.operator D)
      (diagonal_le_normalizer_upper D (g.mem_diagonal D)) x)
    hFixRoot c hc (hKaz _ hAvgDiag)
  have hFixedColumn (f : K ↪ CC D) (i : CC D) (hi : ∀ a, f a ≠ i) :
      (ColumnInvariantProjections.family (columnAction U D)).proj i (V f) = V f := by
    apply Submodule.starProjection_eq_self_iff.mpr
    intro g hg
    exact (mem_fixed U _ _).mp (hInv f) g (column_le_outside_tuple D f i hi hg)
  have hRest (f g : K ↪ CC D) (hfg : ¬ overlap f g) :
      ⟪V f - expectation U (upper D) (V f), V g - expectation U (upper D) (V g)⟫_ℝ = 0 := by
    have h := CommutingColumnProjections.tuple_residual
      (ColumnInvariantProjections.family (columnAction U D))
      f g hfg (V f) (V g) (hFixedColumn f) (hFixedColumn g)
    rw [columns_projection_eq_upper U D, columns_projection_eq_upper U D] at h
    exact h
  exact tuple_average_sq_bound V hNorm (fixed U (upper D)) hRest c hc hm hProj

omit [Fintype (K ↪ CC D)] [Fintype (L ↪ CC D)] in
/-- The exact coordinate-span angle, with the paper's coefficient
((2+4/c²)k\ell/(m-k\ell)), for any ordered disjoint extra tuples. -/
theorem coordinate_angle
    (f₀ : K ↪ CC D) (g₀ : L ↪ CC D) (hDisjoint : ¬ overlap f₀ g₀)
    (v w : H) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hVFixed : v ∈ fixed U (outside (tupleSpan D f₀)))
    (hWFixed : w ∈ fixed U (outside (tupleSpan D g₀)))
    (hVOrtho : v ∈ (fixed U (outside D))ᗮ)
    (hWOrtho : w ∈ (fixed U (outside D))ᗮ)
    (c : ℝ) (hc : 0 < c) (hm : 0 < (Fintype.card (CC D) : ℝ))
    (hSize : (Fintype.card K : ℝ) * Fintype.card L < Fintype.card (CC D))
    (hKaz : KazhdanMovement U D c) :
    |⟪v, w⟫_ℝ| ≤ (2 + 4 / c ^ 2) * ((Fintype.card K : ℝ) * Fintype.card L) /
      ((Fintype.card (CC D) : ℝ) - (Fintype.card K : ℝ) * Fintype.card L) := by
  classical
  let _ := Fintype.ofFinite (K ↪ CC D)
  let _ := Fintype.ofFinite (L ↪ CC D)
  let _ : Nonempty (K ↪ CC D) := ⟨f₀⟩
  let _ : Nonempty (L ↪ CC D) := ⟨g₀⟩
  let V := orbit (permAction U D) v f₀
  let W := orbit (permAction U D) w g₀
  apply angle_of_tuple_averages V W (fun _ => (orbit_norm _ _ _ _).le.trans hv)
    (fun _ => (orbit_norm _ _ _ _).le.trans hw) c _ hm hSize
  · intro f g hfg
    exact same_inner_of_disjoint (permAction U D) (permAction_mul U D)
      v w f₀ f g₀ g hDisjoint hfg
      (permAction_fixes_base U D f₀ v hVFixed) (permAction_fixes_base U D g₀ w hWFixed)
  · exact orbit_mean_sq U D f₀ v hv hVFixed hVOrtho c hc hm hKaz
  · exact orbit_mean_sq U D g₀ w hw hWFixed hWOrtho c hc hm hKaz

end Papers.LowTotalDegree.BCSHalting.ElementaryCoordinateAngle
