module

public import Papers.LowTotalDegree.BCSHalting.BinarySpanStabilizers
import Mathlib.Tactic

/-! A binary matrix fixing an actual binary span pointwise belongs to
its elementary span subgroup. This is stronger than normalization
and is used for choice-independence of the corrected code extension. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinaryPointwiseSpanFixer

open Matrix CorrectedCodeMatrixAction ElementaryBlockColumns BinaryLinearElementary
open BinaryAdaptedCoordinates BinarySpanTransport BinarySpanAngle

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A]

section Block

variable (D : Set I) [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)]

theorem pointwise_block_mem
    (F : (Matrix (Dᶜ : Set I) (Dᶜ : Set I) A)ˣ) (hF : F ∈ elementary (Dᶜ : Set I) A)
    (B : Matrix D (Dᶜ : Set I) A) (M : elementary I A)
    (hM : M.val.val = Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks 1 B 0 F.val)) : M ∈ outside D := by
  let B' := B * F.inv
  have hB' : B' * F.val = B := by
    change (B * F.inv) * F.val = B
    rw [Matrix.mul_assoc, F.inv_val, Matrix.mul_one]
  obtain ⟨C, hC, hCe⟩ := ElementaryUpperBlock.unitsHom_mem_upper_image D B'
  let F' := ElementaryDiagonalBlock.elementaryInclusion D ⟨F, hF⟩
  have hF' : F' ∈ ElementaryBlockColumns.diagonal D :=
    (ElementaryDiagonalBlock.elementaryInclusion_range D).le ⟨⟨F, hF⟩, rfl⟩
  have he : M = C * F' := by
    apply Subtype.ext
    apply Units.ext
    change M.val.val = C.val.val * F'.val.val
    rw [hM]
    have hc : C.val.val = Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks 1 B' 0 1) := congrArg Units.val hCe
    have hf : F'.val.val = Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks 1 0 0 F.val) := rfl
    rw [hc, hf, ← map_mul, Matrix.fromBlocks_multiply]
    simp only [one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, hB']
  rw [he, outside_eq_sup]
  exact Subgroup.mul_mem _
    ((le_sup_right : upper D ≤ ElementaryBlockColumns.diagonal D ⊔ upper D) hC)
    ((le_sup_left : ElementaryBlockColumns.diagonal D ≤
      ElementaryBlockColumns.diagonal D ⊔ upper D) hF')

end Block

variable [CharP A 2]

theorem coordinate_pointwise_mem (D : Set I) (M : (Matrix I I (ZMod 2))ˣ)
    (hFix : ∀ x ∈ coordinateSpan D, linearOfUnit M x = x) :
    binaryGL (A := A) M ∈ outside D := by
  classical
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite (Dᶜ : Set I)
  let BR : Matrix (Dᶜ : Set I) (Dᶜ : Set I) (ZMod 2) := M.val.submatrix Subtype.val Subtype.val
  let TR : Matrix D (Dᶜ : Set I) (ZMod 2) := M.val.submatrix Subtype.val Subtype.val
  have hColumn (i j : I) (hj : j ∈ D) :
      M.val i j = (Pi.single j (1 : ZMod 2) : Columns (I := I)) i := by
    have hS : Pi.single j (1 : ZMod 2) ∈ coordinateSpan D := by
      intro k hk
      have hne : k ≠ j := by intro hjk; subst k; exact hk hj
      simp [hne]
    have hc := congrFun (hFix (Pi.single j 1) hS) i
    simpa [linearOfUnit_apply, Matrix.mulVec_single, Matrix.col] using hc
  have hBlock : M.val = Matrix.reindexRingEquiv (ZMod 2) (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks 1 TR 0 BR) := by
    ext i j
    let e := Equiv.Set.sumCompl D
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    change M.val (e i) (e j) = (Matrix.fromBlocks 1 TR 0 BR) (e.symm (e i)) (e.symm (e j))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · change M.val i.val j.val = (1 : Matrix D D (ZMod 2)) i j
      rw [hColumn _ _ j.property, Matrix.one_apply]
      by_cases hij : i.val = j.val
      · have he' : i = j := Subtype.ext hij
        subst j
        simp
      · have hne : i ≠ j := fun he => hij (congrArg Subtype.val he)
        simp [hij, hne]
    · rfl
    · change M.val i.val j.val = 0
      rw [hColumn _ _ j.property]
      have hne : i.val ≠ j.val := fun he => i.property (he.symm ▸ j.property)
      simp [hne]
    · rfl
  have hdet : BR.det = 1 := by
    have h : M.val.det = 1 := (unitToSL M).property
    rw [hBlock] at h
    change (Matrix.reindex (Equiv.Set.sumCompl D) (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks 1 TR 0 BR)).det = 1 at h
    rwa [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h
  obtain ⟨F, hF⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hdet]; exact isUnit_one)
  let FF := binaryUnits (A := A) (unitToSL F)
  let B := TR.map (scalarEmbedding (A := A))
  apply pointwise_block_mem D FF (binaryUnits_mem_elementary (unitToSL F)) B
  change (scalarEmbedding (A := A)).mapMatrix M.val =
    Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks 1 B 0 ((scalarEmbedding (A := A)).mapMatrix F.val))
  rw [hF, hBlock]
  ext i j
  let e := Equiv.Set.sumCompl D
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change scalarEmbedding ((Matrix.fromBlocks 1 TR 0 BR) (e.symm (e i)) (e.symm (e j))) =
    (Matrix.fromBlocks 1 B 0 ((scalarEmbedding (A := A)).mapMatrix BR))
      (e.symm (e i)) (e.symm (e j))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · change scalarEmbedding ((1 : Matrix D D (ZMod 2)) i j) = (1 : Matrix D D A) i j
    rw [Matrix.one_apply, Matrix.one_apply]
    split <;> simp only [map_one, map_zero]
  · rfl
  · exact map_zero _
  · rfl

theorem pointwise_mem_spanStabilizer (V : Submodule (ZMod 2) (Columns (I := I)))
    (M : (Matrix I I (ZMod 2))ˣ) (hM : ∀ x ∈ V, linearOfUnit M x = x) :
    binaryGL (A := A) M ∈ spanStabilizer V := by
  obtain ⟨D, N, hV⟩ := representable_span V
  let S := N⁻¹ * M * N
  have hFix (x : Columns (I := I)) (hx : x ∈ coordinateSpan D) : linearOfUnit S x = x := by
    have hNx : linearOfUnit N x ∈ V := by
      rw [← hV]
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    unfold S
    rw [linearOfUnit_mul, linearOfUnit_mul, hM _ hNx, linearOfUnit_inv_apply]
  have hInside := coordinate_pointwise_mem (A := A) D S hFix
  rw [spanStabilizer_eq_of_transport (A := A) V D N hV]
  refine ⟨binaryGL S, hInside, ?_⟩
  change binaryGL (A := A) N * binaryGL S * (binaryGL N)⁻¹ = binaryGL M
  unfold S
  simp only [map_mul, map_inv]
  group

end Papers.LowTotalDegree.BCSHalting.BinaryPointwiseSpanFixer
