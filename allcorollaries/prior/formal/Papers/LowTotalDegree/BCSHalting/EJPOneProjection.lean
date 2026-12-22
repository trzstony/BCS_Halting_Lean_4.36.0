module

public import Papers.LowTotalDegree.BCSHalting.EJPrecisionBounds
import Mathlib.Tactic

/-! Transfer the checked P₁ estimate from the finite-verifier alphabet to
the coordinate subgroup in the exact action on the corrected-code space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJPOneProjection

open MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open MatrixBlockTransport MatrixBlockDecomposition
open MatrixSOSKazhdanInputs MatrixRationalSOSSearch
open PrecisionPOneGroup EJPrecisionBounds
open CorrectedCodeMatrixAction (root fixColumn root_mem_fixColumn)
open HilbertSubgroupProjection EJComplexDiagonal EJOrbitMovement
open scoped BigOperators

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem topEmbed_injective (n : ℕ) : Function.Injective (topEmbed n) := by
  intro a b hab
  have he := (Matrix.reindexRingEquiv A (split n)).injective
    (congrArg Units.val hab)
  apply Units.ext
  ext i j
  exact congrArg (fun X => X (.inl i) (.inl j)) he

abbrev ColumnZero (n : ℕ) : Subgroup (CorrectedCodeMatrixAction.elementary (Fin (n + 4)) A) :=
  fixColumn 0

theorem top_fixColumn_mapsTo (n : ℕ) :
    ColumnZero n ≤ (group (n + 1) (pOneLabel (n + 1))).comap
      ((topEmbed (n + 1)).comp (CorrectedCodeMatrixAction.elementary (Fin (n + 4)) A).subtype) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, j, hij, hj, a, rfl⟩
  change topEmbed (n + 1) (FiniteMatrixSpecialization.transvectionUnit i j hij a) ∈
    group (n + 1) (pOneLabel (n + 1))
  rw [pOne_group, topEmbed_single]
  exact Subgroup.subset_closure ⟨i, j, hij, Ne.symm hj, a, rfl⟩

def columnToMachine (n : ℕ) : ColumnZero n →* group (n + 1) (pOneLabel (n + 1)) :=
  (((topEmbed (n + 1)).comp (CorrectedCodeMatrixAction.elementary (Fin (n + 4)) A).subtype).comp
    (ColumnZero n).subtype).codRestrict _ (fun g => top_fixColumn_mapsTo n g.property)

theorem columnToMachine_bijective (n : ℕ) : Function.Bijective (columnToMachine n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact topEmbed_injective (n + 1) (congrArg Subtype.val h)
  · let f := (topEmbed (n + 1)).comp
      (CorrectedCodeMatrixAction.elementary (Fin (n + 4)) A).subtype
    have hMap : group (n + 1) (pOneLabel (n + 1)) ≤ (ColumnZero n).map f := by
      rw [pOne_group]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, j, hij, hj, a, rfl⟩
      refine ⟨root i j hij a, root_mem_fixColumn i j 0 hij (Ne.symm hj) a, ?_⟩
      exact topEmbed_single (n + 1) hij a
    intro g
    obtain ⟨x, hx, he⟩ := hMap g.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

def columnEquiv (n : ℕ) : ColumnZero n ≃* group (n + 1) (pOneLabel (n + 1)) :=
  MulEquiv.ofBijective (columnToMachine n) (columnToMachine_bijective n)

/-- The literal generator, in the unpadded elementary group used in §7. -/
def columnGenerator (n : ℕ) (s : POneLetter (n + 1)) : ColumnZero n :=
  ⟨root s.val.1.val.1 s.val.1.val.2 s.val.1.property (coeff (FreeAlgebra.ι (ZMod 2)) s.val.2),
    root_mem_fixColumn _ _ 0 _ (Ne.symm s.property) _⟩

theorem columnEquiv_generator (n : ℕ) (s : POneLetter (n + 1)) :
    columnEquiv n (columnGenerator n s) = denote (n + 1) (pOneLabel (n + 1)) [(s, false)] := by
  apply Subtype.ext
  change topEmbed (n + 1) (FiniteMatrixSpecialization.transvectionUnit _ _ s.val.1.property _) = _
  rw [topEmbed_single]
  change _ = pValue (n + 1) s.val * 1
  rw [mul_one]
  rfl

/-- The general quantitative convexity step for a subgroup of a unitary action. -/
theorem fixed_distance_of_orbit {G : Type} [Group G] (U : G →* K ≃ₗᵢ[ℂ] K)
    (P : Subgroup G) (v : K) (a : ℝ) (ha : 0 ≤ a)
    (hOrbit : ∀ g ∈ P, ‖U g v - v‖ ≤ a) :
    ‖(fixed U P)ᗮ.starProjection v‖ ≤ a := by
  let W := fixed U P
  let w := Wᗮ.starProjection v
  change ‖w‖ ≤ a
  by_contra! h
  have hw : w ∈ Wᗮ := Wᗮ.starProjection_apply_mem v
  have hsq : ‖w‖ ^ 2 / 2 < ‖w‖ ^ 2 := by
    linarith only [sq_pos_of_pos (ha.trans_lt h)]
  let _ := InnerProductSpace.rclikeToReal ℂ K
  obtain ⟨g, hg, hmove⟩ := orbit_moves (realAction U) P w ‖w‖ (norm_nonneg _)
    (orthogonal_realAction U P w hw) hsq
  change ‖w‖ ≤ ‖U g w - w‖ at hmove
  have hFix : U g (W.starProjection v) = W.starProjection v :=
    (W.starProjection_apply_mem v) g hg
  have he : U g w - w = U g v - v := by
    change U g (Wᗮ.starProjection v) - Wᗮ.starProjection v = _
    rw [Submodule.starProjection_orthogonal_val, map_sub, hFix, sub_sub_sub_cancel_right]
  rw [he] at hmove
  exact (not_le_of_gt h) (hmove.trans (hOrbit g hg))

theorem column_displacement (n : ℕ)
    (U : CorrectedCodeMatrixAction.elementary (Fin (n + 4)) A →* K ≃ₗᵢ[ℂ] K)
    (v : K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgen : ∀ s : POneLetter (n + 1), ‖U (columnGenerator n s).val v - v‖ ≤ δ)
    (g : ColumnZero n) : ‖U g.val v - v‖ ≤ (pOneFactor n : ℝ) * δ := by
  let V := (U.comp (ColumnZero n).subtype).comp (columnEquiv n).symm.toMonoidHom
  have he (x : ColumnZero n) : V (columnEquiv n x) v = U x.val v := by
    change U (((columnEquiv n).symm (columnEquiv n x)).val) v = _
    rw [MulEquiv.symm_apply_apply]
  have hV (s : POneLetter (n + 1)) :
      ‖V (denote (n + 1) (pOneLabel (n + 1)) [(s, false)]) v - v‖ ≤ δ := by
    rw [← columnEquiv_generator, he]
    exact hgen s
  have h := EJPOneDisplacement.pOne_uniform n V v δ hV (columnEquiv n g)
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pOne_le_factor n) hδ)

theorem column_fixed_distance (n : ℕ)
    (U : CorrectedCodeMatrixAction.elementary (Fin (n + 4)) A →* K ≃ₗᵢ[ℂ] K)
    (v : K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgen : ∀ s : POneLetter (n + 1), ‖U (columnGenerator n s).val v - v‖ ≤ δ) :
    ‖(fixed U (ColumnZero n))ᗮ.starProjection v‖ ≤ (pOneFactor n : ℝ) * δ :=
  fixed_distance_of_orbit U _ v _ (by positivity)
    (fun g hg => column_displacement n U v δ hδ hgen ⟨g, hg⟩)

theorem column_fixed_energy (n : ℕ)
    (U : CorrectedCodeMatrixAction.elementary (Fin (n + 4)) A →* K ≃ₗᵢ[ℂ] K) (v : K) :
    ‖(fixed U (ColumnZero n))ᗮ.starProjection v‖ ^ 2 ≤ (pOneFactor n : ℝ) ^ 2 *
      ∑ s : POneLetter (n + 1), ‖U (columnGenerator n s).val v - v‖ ^ 2 := by
  let E := ∑ s : POneLetter (n + 1), ‖U (columnGenerator n s).val v - v‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGen (s : POneLetter (n + 1)) : ‖U (columnGenerator n s).val v - v‖ ≤ Real.sqrt E :=
    (Real.le_sqrt (norm_nonneg _) hE).mpr
      (Finset.single_le_sum (fun t _ => sq_nonneg ‖U (columnGenerator n t).val v - v‖)
        (Finset.mem_univ s))
  have hp := column_fixed_distance n U v (Real.sqrt E) (Real.sqrt_nonneg E) hGen
  calc
    _ ≤ ((pOneFactor n : ℝ) * Real.sqrt E) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hE]

end Papers.LowTotalDegree.BCSHalting.EJPOneProjection
