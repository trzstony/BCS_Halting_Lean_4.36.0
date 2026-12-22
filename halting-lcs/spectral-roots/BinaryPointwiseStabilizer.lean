import AbstractBinarySpanAngle

/-! The binary pointwise stabilizer is contained in the actual root
subgroup attached to its span. This uses a binary matrix factorization
only in the source of the lift, not in the target group. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.BinaryPointwiseStabilizer

open Papers.LowTotalDegree.BCSHalting
open AbstractBinarySpanAngle AbstractColumnStabilizer RootSystem
open Matrix BinaryAdaptedCoordinates BinarySpanTransport BinaryLinearElementary
open scoped MatrixGroups

variable {I A G : Type} [Fintype I] [DecidableEq I]
variable [Ring A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))

private theorem binary_root_subgroup_le_outside (D : Set I)
    (Q : Set (CorrectedCodeMatrixAction.elementary I (ZMod 2)))
    (hQ : ∀ q ∈ Q, ∃ (i j : I) (hij : i ≠ j) (a : ZMod 2),
      q = CorrectedCodeMatrixAction.root i j hij a ∧ j ∉ D) :
    (Subgroup.closure Q).map (CorrectedCodeMatrixAction.elementary I (ZMod 2)).subtype ≤
      (outside (A := A) (G := G) D).comap B.hom := by
  rw [Subgroup.map_le_iff_le_comap]
  apply (Subgroup.closure_le _).mpr
  intro g hg
  obtain ⟨i, j, hij, a, rfl, ho⟩ := hQ g hg
  change B.hom (FiniteMatrixSpecialization.transvectionUnit i j hij a) ∈ outside (A := A) D
  rcases LinearShearDegrees.eq_zero_or_one a with rfl | rfl
  · rw [FiniteMatrixSpecialization.transvectionUnit_zero, map_one]
    exact Subgroup.one_mem _
  rw [B.root_one]
  exact outside_of_root hij ho (1 : A)

private theorem units_elementary {J : Type} [Fintype J] [DecidableEq J]
    (M : (Matrix J J (ZMod 2))ˣ) : M ∈ CorrectedCodeMatrixAction.elementary J (ZMod 2) := by
  have h : (binaryGL (A := ZMod 2) M).val = M := by
    apply Units.ext
    ext i j
    change scalarEmbedding (A := ZMod 2) (M.val i j) = M.val i j
    rcases LinearShearDegrees.eq_zero_or_one (M.val i j) with h | h <;> simp [h]
  rw [← h]
  exact (binaryGL (A := ZMod 2) M).property

/-- A binary pointwise fixer of a coordinate span has image in the
actual outside-root subgroup. -/
theorem coordinate_mem_outside (D : Set I) (M : (Matrix I I (ZMod 2))ˣ)
    (h : ∀ v ∈ coordinateSpan D, linearOfUnit M v = v) :
    B.hom M ∈ outside (A := A) D := by
  classical
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite (Dᶜ : Set I)
  have hEntry (i : I) (j : D) : M.val i j.val =
      (Pi.single j.val (1 : ZMod 2) : I → ZMod 2) i := by
    have hv : (Pi.single j.val (1 : ZMod 2) : I → ZMod 2) ∈ coordinateSpan D := by
      intro k hk
      have hne : k ≠ j.val := fun e => hk (e.symm ▸ j.property)
      simp [hne]
    have he := congrFun (h (Pi.single j.val 1) hv) i
    simpa [linearOfUnit_apply, Matrix.mulVec_single, Matrix.col] using he
  let BR : Matrix (Dᶜ : Set I) (Dᶜ : Set I) (ZMod 2) := M.val.submatrix Subtype.val Subtype.val
  let TR : Matrix D (Dᶜ : Set I) (ZMod 2) := M.val.submatrix Subtype.val Subtype.val
  have hBlock : M.val = Matrix.reindexRingEquiv (ZMod 2) (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks (1 : Matrix D D (ZMod 2)) TR 0 BR) := by
    ext i j
    let e := Equiv.Set.sumCompl D
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    change M.val (e i) (e j) =
      (Matrix.fromBlocks (1 : Matrix D D (ZMod 2)) TR 0 BR)
        (e.symm (e i)) (e.symm (e j))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · change M.val i.val j.val = (1 : Matrix D D (ZMod 2)) i j
      rw [hEntry i.val j]
      by_cases he : i = j
      · subst j
        simp
      · have hv : i.val ≠ j.val := fun e => he (Subtype.ext e)
        simp [he, hv]
    · rfl
    · change M.val i.val j.val = 0
      have he : i.val ≠ j.val := fun e => i.property (e.symm ▸ j.property)
      simpa [he] using hEntry i.val j
    · rfl
  have hdet : BR.det = 1 := by
    have hMdet : M.val.det = 1 := (unitToSL M).property
    rw [hBlock] at hMdet
    change (Matrix.reindex (Equiv.Set.sumCompl D) (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks (1 : Matrix D D (ZMod 2)) TR 0 BR)).det = 1 at hMdet
    simpa only [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
      using hMdet
  have hBottom : IsUnit BR := (Matrix.isUnit_iff_isUnit_det _).2 (hdet ▸ isUnit_one)
  obtain ⟨F, hF⟩ := hBottom
  let C' := TR * F.inv
  have hC' : C' * F.val = TR := by
    change (TR * F.inv) * F.val = TR
    rw [Matrix.mul_assoc, F.inv_val, Matrix.mul_one]
  obtain ⟨C, hC, hCe⟩ := ElementaryUpperBlock.unitsHom_mem_upper_image D C'
  let F' := ElementaryDiagonalBlock.elementaryInclusion D ⟨F, units_elementary F⟩
  have hF' : F' ∈ ElementaryBlockColumns.diagonal D :=
    (ElementaryDiagonalBlock.elementaryInclusion_range D).le ⟨⟨F, units_elementary F⟩, rfl⟩
  have he : M = C.val * F'.val := by
    apply Units.ext
    change M.val = C.val.val * F'.val.val
    rw [hBlock, ← hF]
    have hc : C.val.val = Matrix.reindexRingEquiv (ZMod 2) (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks 1 C' 0 1) := congrArg Units.val hCe
    have hf : F'.val.val = Matrix.reindexRingEquiv (ZMod 2) (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks 1 0 0 F.val) := rfl
    rw [hc, hf, ← map_mul, Matrix.fromBlocks_multiply]
    simp only [one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, hC']
  have hc : B.hom C.val ∈ outside (A := A) D := by
    apply binary_root_subgroup_le_outside B D _ _ ⟨C,hC,rfl⟩
    rintro _ ⟨i,j,hij,hi,hj,a,rfl⟩
    exact ⟨i,j,hij,a,rfl,hj⟩
  have hf : B.hom F'.val ∈ outside (A := A) D := by
    apply binary_root_subgroup_le_outside B D _ _ ⟨F',hF',rfl⟩
    rintro _ ⟨i,j,hij,hi,hj,a,rfl⟩
    exact ⟨i,j,hij,a,rfl,hj⟩
  rw [he, map_mul]
  exact Subgroup.mul_mem _ hc hf

/-- The binary pointwise fixer of any span has image in that span's
canonical, transported root-generated subgroup. -/
theorem mem_spanStabilizer
    (V : Submodule (ZMod 2) (Columns (I := I))) (M : (Matrix I I (ZMod 2))ˣ)
    (h : ∀ v ∈ V, linearOfUnit M v = v) :
    B.hom M ∈ spanStabilizer B V := by
  obtain ⟨D, N, hN⟩ := representable_span V
  rw [spanStabilizer_eq_of_transport B V D N hN]
  let L := N⁻¹ * M * N
  have hL : ∀ v ∈ coordinateSpan D, linearOfUnit L v = v := by
    intro v hv
    have hmem : linearOfUnit N v ∈ V := by
      rw [← hN]
      exact ⟨v, hv, rfl⟩
    rw [show L = N⁻¹ * M * N from rfl, linearOfUnit_mul, linearOfUnit_mul,
      h _ hmem, linearOfUnit_inv_apply]
  refine ⟨B.hom L, coordinate_mem_outside B D L hL, ?_⟩
  change B.hom N * B.hom L * (B.hom N)⁻¹ = B.hom M
  rw [show L = N⁻¹ * M * N from rfl, map_mul, map_mul, map_inv]
  group

end HaltingLCS.SpectralRoots.BinaryPointwiseStabilizer
