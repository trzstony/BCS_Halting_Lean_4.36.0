import AbstractEJEnergy
import Papers.LowTotalDegree.BCSHalting.EJKazhdanScalars
import Mathlib.Tactic

/-! The compressed graph estimates in the genuine closed sum of
the constant and vertex-fixed subspaces, culminating in the
12/13 angle between their two orthogonal complements. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.AbstractEJCompressedFields

open Papers.LowTotalDegree.BCSHalting
open RootSystem

open AbstractEJGraph EJGraphSix EJGraphCompression AbstractEJFixedFields AbstractEJEnergy
open EJKazhdanScalars HilbertSubgroupProjection
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I A G : Type} [Group G] [Ring A] [RootSystem I A G]
variable (color : I → Fin 3) (U : G →* H ≃ₗᵢ[ℝ] H)

omit [CompleteSpace H] in
theorem constant_le_closed :
    (constantFields : Submodule ℝ (Fields H)) ≤ closedFields (A := A) color U :=
  le_sup_left.trans (Submodule.le_topologicalClosure _)

omit [CompleteSpace H] in
theorem vertex_le_closed : vertexFields (A := A) color U ≤ closedFields (A := A) color U :=
  le_sup_right.trans (Submodule.le_topologicalClosure _)

omit [CompleteSpace H] in
theorem closedFields_isClosed : IsClosed (closedFields (A := A) color U : Set (Fields H)) := by
  unfold closedFields
  rw [Submodule.topologicalClosure_coe]
  exact isClosed_closure

instance : CompleteSpace (closedFields (A := A) color U) := (closedFields_isClosed (A := A) color U).completeSpace_coe

def asFieldLaplacian (g : Fields H) : Fields H := WithLp.toLp 2 (laplacian (WithLp.ofLp g))

omit [CompleteSpace H] in
theorem delta_mean_zero (g : Fields H) (hg : g ∈ (constantFields : Submodule ℝ (Fields H))ᗮ) :
    asFieldLaplacian g ∈ (constantFields : Submodule ℝ (Fields H))ᗮ := by
  rw [in_constant_orthogonal_iff_mean_zero] at hg ⊢
  have hFlip : ∑ i, g (opposite i) = ∑ i, g i := by
    simp [Fin.sum_univ_succ, opposite]
    abel
  change (∑ i, laplacian (WithLp.ofLp g) i) = 0
  simp only [laplacian_apply, hg, sub_zero, Finset.sum_add_distrib, ← Finset.smul_sum, hFlip,
    smul_zero, add_zero]

theorem compressed_coe (g : zeroMeanFields (A := A) color U) :
    ((compressed (zeroMeanFields (A := A) color U) g : zeroMeanFields (A := A) color U) : Fields H) =
      (closedFields (A := A) color U).starProjection (asFieldLaplacian (g : Fields H)) := by
  let D : Submodule ℝ (Fields H) := constantFields
  let K := closedFields (A := A) color U
  let M := zeroMeanFields (A := A) color U
  let v := (g : Fields H)
  let d := asFieldLaplacian v
  have hg : v ∈ Dᗮ := g.property.2
  have hMean := (in_constant_orthogonal_iff_mean_zero v).mp hg
  have hd : d = (5 : ℝ) • v + flip v := by
    apply WithLp.ofLp_injective
    funext i
    change laplacian (WithLp.ofLp v) i = _
    rw [laplacian_apply, hMean, sub_zero]
    rfl
  have hc : ((compressed M g : M) : Fields H) = M.starProjection d := by
    rw [hd, map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr g.property]
    rfl
  rw [hc]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (M.starProjection_apply_mem d).1
  · intro w hw
    have hDp : D.starProjection w ∈ K :=
      constant_le_closed (A := A) color U (D.starProjection_apply_mem w)
    let u := w - D.starProjection w
    have hu : u ∈ M := ⟨sub_mem hw hDp, D.sub_starProjection_mem_orthogonal w⟩
    have he := Submodule.starProjection_inner_eq_zero d u hu
    have hr : d - M.starProjection d ∈ Dᗮ :=
      sub_mem (delta_mean_zero v hg) (M.starProjection_apply_mem d).2
    have hs := (Submodule.mem_orthogonal _ _).1 hr _ (D.starProjection_apply_mem w)
    have hwSplit : w = u + D.starProjection w := (sub_add_cancel _ _).symm
    change ⟪d - M.starProjection d, w⟫_ℝ = 0
    rw [hwSplit, inner_add_right, he, zero_add, real_inner_comm]
    exact hs

theorem vertex_projection_apply (f : Fields H) (i : Vert) :
    (vertexFields (A := A) color U).starProjection f i = expectation U (vertex (A := A) color i) (f i) := by
  let p : Fields H := WithLp.toLp 2 (fun j => expectation U (vertex (A := A) color j) (f j))
  have hp : p ∈ vertexFields (A := A) color U :=
    fun j => (fixed U (vertex (A := A) color j)).starProjection_apply_mem (f j)
  have h : (vertexFields (A := A) color U).starProjection f = p := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp
    intro w hw
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro j _
    change ⟪f j - expectation U (vertex (A := A) color j) (f j), w j⟫_ℝ = 0
    exact Submodule.starProjection_inner_eq_zero _ _ (hw j)
  rw [h]

theorem vertex_projection_complement_apply (f : Fields H) (i : Vert) :
    (vertexFields (A := A) color U)ᗮ.starProjection f i =
      (fixed U (vertex (A := A) color i))ᗮ.starProjection (f i) := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val]
  change f i - (vertexFields (A := A) color U).starProjection f i =
    f i - expectation U (vertex (A := A) color i) (f i)
  rw [vertex_projection_apply]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem norm_four_sq (a b c d : H) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc
      _ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ _ := by
        gcongr
        exact norm_add_le _ _
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hs, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
    sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖),
    sq_nonneg (‖c‖ - ‖d‖)]

theorem fixed_energy_projection (f : Fields H) :
    ‖(vertexFields (A := A) color U).starProjection (asFieldLaplacian f)‖ ^ 2 ≤
      8 * vertexEnergy (A := A) color U f := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [vertex_projection_apply]
  have h (i : Vert) :
      ‖expectation U (vertex (A := A) color i) ((asFieldLaplacian f) i)‖ ^ 2 ≤
        4 * outSum (fun i j => ‖expectation U (vertex (A := A) color i) (diff f i j)‖ ^ 2) i := by
    change ‖expectation U (vertex (A := A) color i) (laplacian (WithLp.ofLp f) i)‖ ^ 2 ≤ _
    rw [laplacian_eq_outgoing, map_add, map_add, map_add, outSum, shortSum, longSum]
    linarith only [norm_four_sq (expectation U (vertex (A := A) color i) (diff f i (shortA i)))
      (expectation U (vertex (A := A) color i) (diff f i (shortB i)))
      (expectation U (vertex (A := A) color i) (diff f i (longA i)))
      (expectation U (vertex (A := A) color i) (diff f i (longB i)))]
  unfold vertexEnergy
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Vert)) => h i)
  rw [← Finset.mul_sum] at hh
  linarith only [hh]

theorem fixed_projection_compression (g x : zeroMeanFields (A := A) color U)
    (hg : compressed (zeroMeanFields (A := A) color U) g = x) :
    (vertexFields (A := A) color U).starProjection (x : Fields H) =
      (vertexFields (A := A) color U).starProjection (asFieldLaplacian (g : Fields H)) := by
  let W := vertexFields (A := A) color U
  let K := closedFields (A := A) color U
  have hx := compressed_coe (A := A) color U g
  rw [hg] at hx
  rw [hx]
  exact congrArg (fun T : Fields H →L[ℝ] Fields H => T (asFieldLaplacian (g : Fields H)))
    (Submodule.starProjection_comp_starProjection_of_le (vertex_le_closed (A := A) color U))

theorem residual_projection_compression (g x : zeroMeanFields (A := A) color U)
    (hg : compressed (zeroMeanFields (A := A) color U) g = x) :
    ‖(vertexFields (A := A) color U)ᗮ.starProjection (x : Fields H)‖ ^ 2 ≤
      vertexResidual (A := A) color U (g : Fields H) := by
  let W := vertexFields (A := A) color U
  let K := closedFields (A := A) color U
  let d := asFieldLaplacian (g : Fields H)
  have hx : (x : Fields H) = K.starProjection d := by
    rw [← hg]
    exact compressed_coe (A := A) color U g
  have hW : W.starProjection (x : Fields H) = W.starProjection d :=
    fixed_projection_compression (A := A) color U g x hg
  have he : Wᗮ.starProjection (x : Fields H) = K.starProjection (Wᗮ.starProjection d) := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
      map_sub, hW, ← hx, Submodule.starProjection_eq_self_iff.mpr
        (vertex_le_closed (A := A) color U (W.starProjection_apply_mem d))]
  have hb : ‖Wᗮ.starProjection d‖ ^ 2 = vertexResidual (A := A) color U (g : Fields H) := by
    rw [PiLp.norm_sq_eq_of_L2]
    unfold vertexResidual
    apply Finset.sum_congr rfl
    intro i _
    change ‖(vertexFields (A := A) color U)ᗮ.starProjection d i‖ ^ 2 = _
    rw [vertex_projection_complement_apply]
    rfl
  change ‖Wᗮ.starProjection (x : Fields H)‖ ^ 2 ≤ _
  rw [he, ← hb]
  exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le _) 2

variable [CharP A 2]

theorem orthogonal_codistance (hSurj : Function.Surjective color) (x : zeroMeanFields (A := A) color U) :
    ‖(vertexFields (A := A) color U)ᗮ.starProjection (x : Fields H)‖ ^ 2 ≤
      (12 / 13 : ℝ) * ‖(x : Fields H)‖ ^ 2 := by
  obtain ⟨g, hg⟩ := compressed_surjective (zeroMeanFields (A := A) color U) x
  have hMean := (in_constant_orthogonal_iff_mean_zero (g : Fields H)).mp g.property.2
  have hSpectral := energy_of_preimage_le (zeroMeanFields (A := A) color U) g x hMean hg
  have hAngle := residual_total (A := A) color U hSurj (g : Fields H) g.property.1
  have hResidual := residual_projection_compression (A := A) color U g x hg
  have hTriangle := triangle_total (A := A) color U hSurj (g : Fields H) g.property.1
  have hFixed := fixed_energy_projection (A := A) color U (g : Fields H)
  rw [← fixed_projection_compression (A := A) color U g x hg] at hFixed
  have hSplit := (vertexFields (A := A) color U).norm_sq_eq_add_norm_sq_starProjection (x : Fields H)
  have hFixed' :
      (‖(x : Fields H)‖ ^ 2 - ‖(vertexFields (A := A) color U)ᗮ.starProjection (x : Fields H)‖ ^ 2) / 8 ≤
        vertexEnergy (A := A) color U (g : Fields H) := by linarith only [hFixed, hSplit]
  exact codistance_bound _ _ _ _ _ (rootEnergy_nonneg (A := A) color U (g : Fields H))
    (hResidual.trans hAngle) hTriangle hSpectral hFixed'

end HaltingLCS.SpectralRoots.AbstractEJCompressedFields
