module

public import Papers.LowTotalDegree.BCSHalting.ElementaryUpperBlock
public import Papers.LowTotalDegree.BCSHalting.ElementaryInsideBlock
public import Papers.LowTotalDegree.BCSHalting.BinaryLinearElementary
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! Actual geometric normalization of coordinate-span stabilizers by the
binary setwise stabilizer. The checked factorization uses the rectangular
upper block and the two diagonal elementary block inclusions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryParabolicNormalizer

open Matrix CorrectedCodeMatrixAction ElementaryBlockColumns ElementaryInsideNormalizer
open BinaryLinearElementary

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A]
variable (D : Set I) [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)]

/-- An upper block triangular element whose two diagonal blocks are
elementary normalizes the coordinate-span pointwise stabilizer. -/
theorem block_upper_mem_normalizer
    (T : (Matrix D D A)ˣ) (F : (Matrix (Dᶜ : Set I) (Dᶜ : Set I) A)ˣ)
    (hT : T ∈ elementary D A) (hF : F ∈ elementary (Dᶜ : Set I) A)
    (B : Matrix D (Dᶜ : Set I) A) (M : elementary I A)
    (hM : M.val.val = Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks T.val B 0 F.val)) :
    M ∈ Subgroup.normalizer (↑(outside (A := A) D) : Set (elementary I A)) := by
  let B' := B * F.inv
  have hB' : B' * F.val = B := by
    change (B * F.inv) * F.val = B
    rw [Matrix.mul_assoc, F.inv_val, Matrix.mul_one]
  have hC := ElementaryUpperBlock.unitsHom_mem_upper_image D B'
  obtain ⟨C, hC, hCeq⟩ := hC
  have hT' := ElementaryInsideBlock.unitInclusion_mem_inside_image D hT
  obtain ⟨T', hT', hTeq⟩ := hT'
  let F' := ElementaryDiagonalBlock.elementaryInclusion D ⟨F, hF⟩
  have hF' : F' ∈ ElementaryBlockColumns.diagonal D :=
    (ElementaryDiagonalBlock.elementaryInclusion_range D).le ⟨⟨F, hF⟩, rfl⟩
  have he : M = C * T' * F' := by
    apply Subtype.ext
    apply Units.ext
    change M.val.val = C.val.val * T'.val.val * F'.val.val
    rw [hM]
    have hc : C.val.val = Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks 1 B' 0 1) := congrArg Units.val hCeq
    have ht : T'.val.val = Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks T.val 0 0 1) := congrArg Units.val hTeq
    have hf : F'.val.val = Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks 1 0 0 F.val) := rfl
    rw [hc, ht, hf, ← map_mul, ← map_mul, Matrix.fromBlocks_multiply]
    simp only [one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [Matrix.fromBlocks_multiply]
    simp only [mul_one, one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hB']
  have hC' : C ∈ outside D := by
    rw [outside_eq_sup]
    exact (le_sup_right : ElementaryBlockColumns.upper D ≤ _) hC
  have hF'' : F' ∈ outside D := by
    rw [outside_eq_sup]
    exact (le_sup_left : ElementaryBlockColumns.diagonal D ≤ _) hF'
  rw [he]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.le_normalizer hC')
    (inside_le_normalizer_outside D hT')) (Subgroup.le_normalizer hF'')

variable [CharP A 2]

omit [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)] in
/-- A binary invertible matrix with the lower-left block zero has
invertible diagonal blocks over the binary field. Their scalar
extensions are elementary in the corresponding blocks. -/
theorem binary_block_upper_mem_normalizer (M : (Matrix I I (ZMod 2))ˣ)
    (hZero : ∀ i ∉ D, ∀ j ∈ D, M.val i j = 0) :
    binaryGL (A := A) M ∈ Subgroup.normalizer (↑(outside (A := A) D) : Set (elementary I A)) := by
  classical
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite (Dᶜ : Set I)
  let TL : Matrix D D (ZMod 2) := M.val.submatrix Subtype.val Subtype.val
  let BR : Matrix (Dᶜ : Set I) (Dᶜ : Set I) (ZMod 2) := M.val.submatrix Subtype.val Subtype.val
  let TR : Matrix D (Dᶜ : Set I) (ZMod 2) := M.val.submatrix Subtype.val Subtype.val
  have hBlock : M.val = Matrix.reindexRingEquiv (ZMod 2) (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks TL TR 0 BR) := by
    ext i j
    let e := Equiv.Set.sumCompl D
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    change M.val (e i) (e j) = (Matrix.fromBlocks TL TR 0 BR) (e.symm (e i)) (e.symm (e j))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · exact hZero _ i.property _ j.property
    · rfl
  have hdet : TL.det * BR.det = 1 := by
    have hMdet : M.val.det = 1 := (unitToSL M).property
    rw [hBlock] at hMdet
    change (Matrix.reindex (Equiv.Set.sumCompl D) (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks TL TR 0 BR)).det = 1 at hMdet
    rwa [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁] at hMdet
  have hTop : IsUnit TL := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.mpr (fun h => by simp [h] at hdet))
  have hBottom : IsUnit BR := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.mpr (fun h => by simp [h] at hdet))
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨F, hF⟩ := hBottom
  let T' := binaryUnits (A := A) (unitToSL T)
  let F' := binaryUnits (A := A) (unitToSL F)
  let B := TR.map (scalarEmbedding (A := A))
  apply block_upper_mem_normalizer D T' F'
    (binaryUnits_mem_elementary (unitToSL T)) (binaryUnits_mem_elementary (unitToSL F)) B
    (binaryGL M)
  change (scalarEmbedding (A := A)).mapMatrix M.val =
    Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks ((scalarEmbedding (A := A)).mapMatrix T.val) B 0
        ((scalarEmbedding (A := A)).mapMatrix F.val))
  rw [hT, hF, hBlock]
  ext i j
  let e := Equiv.Set.sumCompl D
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change scalarEmbedding ((Matrix.fromBlocks TL TR 0 BR) (e.symm (e i)) (e.symm (e j))) =
    (Matrix.fromBlocks ((scalarEmbedding (A := A)).mapMatrix TL) B 0
      ((scalarEmbedding (A := A)).mapMatrix BR)) (e.symm (e i)) (e.symm (e j))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · exact map_zero _
  · rfl

omit [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)] in
/-- A binary linear automorphism preserving the coordinate span maps
its entirely supported columns back into the span, and therefore
normalizes the actual root-generated pointwise stabilizer. -/
theorem binary_preserves_span_normalizes (M : (Matrix I I (ZMod 2))ˣ)
    (h : ∀ v : I → ZMod 2, (∀ i ∉ D, v i = 0) →
      ∀ i ∉ D, (M.val *ᵥ v) i = 0) :
    binaryGL (A := A) M ∈ Subgroup.normalizer (↑(outside (A := A) D) : Set (elementary I A)) := by
  apply binary_block_upper_mem_normalizer
  intro i hi j hj
  have hSupport (k : I) (hk : k ∉ D) : (Pi.single j (1 : ZMod 2) : I → ZMod 2) k = 0 := by
    have hne : k ≠ j := fun hkj => hk (hkj.symm ▸ hj)
    simp [hne]
  have h' := h (Pi.single j 1) hSupport i hi
  simpa [Matrix.mulVec_single, Matrix.col] using h'

private theorem conjugate_images_eq_of_div {G : Type*} [Group G] (P : Subgroup G)
    (g h : G) (hh : h⁻¹ * g ∈ Subgroup.normalizer (P : Set G)) :
    P.map (MulAut.conj g).toMonoidHom = P.map (MulAut.conj h).toMonoidHom := by
  have hForward (a b : G) (hab : b⁻¹ * a ∈ Subgroup.normalizer (P : Set G)) :
      P.map (MulAut.conj a).toMonoidHom ≤ P.map (MulAut.conj b).toMonoidHom := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(b⁻¹ * a) * x * (b⁻¹ * a)⁻¹,
      (Subgroup.mem_normalizer_iff.mp hab x).mp hx, ?_⟩
    change b * ((b⁻¹ * a) * x * (b⁻¹ * a)⁻¹) * b⁻¹ = a * x * a⁻¹
    group
  apply le_antisymm (hForward g h hh)
  apply hForward
  have hi := (Subgroup.normalizer (P : Set G)).inv_mem hh
  rwa [show (h⁻¹ * g)⁻¹ = g⁻¹ * h by group] at hi

omit [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)] in
/-- For any two binary changes of coordinates differing by an
automorphism preserving the reference span, the transported coordinate
subgroup is identical. Thus binary transport is independent of the
choice of change of coordinates. -/
theorem transported_outside_eq (σ τ : (Matrix I I (ZMod 2))ˣ)
    (h : ∀ v : I → ZMod 2, (∀ i ∉ D, v i = 0) →
      ∀ i ∉ D, ((τ⁻¹ * σ).val *ᵥ v) i = 0) :
    (outside (A := A) D).map (MulAut.conj (binaryGL σ)).toMonoidHom =
      (outside (A := A) D).map (MulAut.conj (binaryGL τ)).toMonoidHom := by
  apply conjugate_images_eq_of_div
  have hNorm := binary_preserves_span_normalizes (A := A) D (τ⁻¹ * σ) h
  rw [map_mul, map_inv] at hNorm
  exact hNorm

end Papers.LowTotalDegree.BCSHalting.ElementaryParabolicNormalizer
