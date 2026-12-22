module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovMonomials
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

/-! Passing finite word cutoff estimates for the relative Kazhdan
argument to the full additive rectangular translation subgroup.
The proof is a strong limit of orthogonal projections, rather than
an assumption that finite-dimensional spectral measures suffice. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovCutoffLimit

open EJKassabovRectangularAction EJKassabovMonomials CorrectedCodeMatrixAction
open HilbertSubgroupProjection Filter
open scoped BigOperators Topology

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

abbrev RingA (X : Type) := FreeAlgebra (ZMod 2) X
abbrev EL (I J X : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :=
  elementary (I ⊕ J) (RingA X)

def cutoff (N : ℕ) : Subgroup (EL I J X) :=
  Subgroup.closure {g | ∃ (i : I) (j : J) (w : List X), w.length < N ∧
    g = upper (Matrix.single i j (monomial w))}

def allTranslations : Subgroup (EL I J X) :=
  (upperMap (I := I) (J := J) (A := RingA X)).range

theorem cutoff_mono : Monotone (cutoff (I := I) (J := J) (X := X)) := by
  intro m n h
  apply Subgroup.closure_mono
  rintro g ⟨i, j, w, hw, rfl⟩
  exact ⟨i, j, w, lt_of_lt_of_le hw h, rfl⟩

theorem cutoff_le_all (N : ℕ) : cutoff (I := I) (J := J) (X := X) N ≤ allTranslations := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨i, j, w, _, rfl⟩
  exact ⟨Multiplicative.ofAdd (Matrix.single i j (monomial w)), rfl⟩

variable (U : EL I J X →* H ≃ₗᵢ[ℝ] H)

omit [CompleteSpace H] in
theorem fixed_full_of_cutoffs (v : H) (hv : ∀ n, v ∈ fixed U (cutoff n)) :
    v ∈ fixed U allTranslations := by
  have hW (i : I) (j : J) (w : List X) :
      U (upper (Matrix.single i j (monomial w))) v = v :=
    hv (w.length + 1) _ (Subgroup.subset_closure ⟨i, j, w, Nat.lt_succ_self _, rfl⟩)
  have hSingle (i : I) (j : J) (a : RingA X) :
      U (upper (Matrix.single i j a)) v = v :=
    polynomial_translation_fixed U v i j (hW i j) a
  rintro g ⟨B, rfl⟩
  let S : AddSubgroup (Matrix I J (RingA X)) :=
    ((stabilizer U v).comap upperMap).toAddSubgroup
  have hB : B.toAdd ∈ S := by
    rw [Matrix.matrix_eq_sum_single B.toAdd]
    apply AddSubgroup.sum_mem
    intro i _
    apply AddSubgroup.sum_mem
    intro j _
    exact hSingle i j _
  exact hB

theorem cutoff_projection_tendsto (v : H) :
    Tendsto (fun n : ℕ => (fixed U (cutoff n))ᗮ.starProjection v) atTop
      (𝓝 ((fixed U allTranslations)ᗮ.starProjection v)) := by
  let M (n : ℕ) := (fixed U (cutoff n))ᗮ
  have hM : Monotone M := fun _ _ h => Submodule.orthogonal_le (fixed_anti U (cutoff_mono h))
  have hEq : (⨆ n, M n).topologicalClosure = (fixed U allTranslations)ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    congr 1
    apply le_antisymm
    · intro v hv
      apply fixed_full_of_cutoffs U v
      intro n
      have hh : M n ≤ ⨆ j, M j := le_iSup M n
      have ht := Submodule.orthogonal_le hh hv
      change v ∈ (fixed U (cutoff n))ᗮᗮ at ht
      rwa [Submodule.orthogonal_orthogonal] at ht
    · intro v hv
      apply (Submodule.mem_orthogonal _ _).2
      intro w hw
      have h : (⨆ n, M n) ≤ (fixed U allTranslations)ᗮ :=
        iSup_le (fun n => Submodule.orthogonal_le (fixed_anti U (cutoff_le_all n)))
      have hh := (Submodule.mem_orthogonal _ _).1 (h hw) v hv
      rwa [real_inner_comm]
  have h := Submodule.starProjection_tendsto_closure_iSup M hM v
  have he : (⨆ n, M n).topologicalClosure.starProjection v =
      (fixed U allTranslations)ᗮ.starProjection v := by
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [← hEq]
      exact (⨆ n, M n).topologicalClosure.starProjection_apply_mem v
    · intro w hw
      have hw' : w ∈ (⨆ n, M n).topologicalClosure := hEq.symm ▸ hw
      exact Submodule.starProjection_inner_eq_zero v w hw'
  rw [he] at h
  exact h


/-- A uniform estimate on the cutoff residual supplies the full
relative bound for every element of the rectangular block. -/
theorem all_translation_move_le (v : H) (R : ℝ)
    (hR : ∀ n, ‖(fixed U (cutoff n))ᗮ.starProjection v‖ ≤ R)
    (g : EL I J X) (hg : g ∈ allTranslations) :
    ‖U g v - v‖ ≤ 2 * R := by
  let P := fixed U allTranslations
  let w := Pᗮ.starProjection v
  have hW : ‖w‖ ≤ R :=
    le_of_tendsto (cutoff_projection_tendsto U v).norm (Eventually.of_forall hR)
  have hp : P.starProjection v ∈ P := P.starProjection_apply_mem v
  have hFix : U g (P.starProjection v) = P.starProjection v := hp g hg
  have he : U g w - w = U g v - v := by
    change U g (Pᗮ.starProjection v) - Pᗮ.starProjection v = _
    rw [Submodule.starProjection_orthogonal_val, map_sub, hFix, sub_sub_sub_cancel_right]
  rw [← he]
  calc
    _ ≤ ‖U g w‖ + ‖w‖ := norm_sub_le _ _
    _ = 2 * ‖w‖ := by rw [LinearIsometryEquiv.norm_map, two_mul]
    _ ≤ _ := by linarith only [hW]

end Papers.LowTotalDegree.BCSHalting.EJKassabovCutoffLimit
