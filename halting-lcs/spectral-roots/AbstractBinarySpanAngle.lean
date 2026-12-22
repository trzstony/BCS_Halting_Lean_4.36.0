import AbstractTupleFixedGeometry
import LinearShearDegrees
import Papers.LowTotalDegree.BCSHalting.BinarySpanTransport

/-! The actual binary-subspace stabilizers of §6.3 in any Steinberg-root
image admitting the manuscript's binary linear lift. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.AbstractBinarySpanAngle

open Papers.LowTotalDegree.BCSHalting
open RootSystem AbstractColumnStabilizer AbstractTupleFixedGeometry
open Matrix BinaryAdaptedCoordinates BinarySpanTransport BinaryLinearElementary ElementaryPermutationRoots
open HilbertSubgroupProjection FixedSpanAngleAveraging
open scoped MatrixGroups



variable {I A G H : Type} [Ring A] [Group G] [RootSystem I A G]

private theorem conj_mem_closure_of_generators {G : Type} [Group G] (s : Set G) (g : G)
    (h : ∀ y ∈ s, g * y * g⁻¹ ∈ Subgroup.closure s)
    {x : G} (hx : x ∈ Subgroup.closure s) : g * x * g⁻¹ ∈ Subgroup.closure s := by
  have hh : Subgroup.closure s ≤ (Subgroup.closure s).comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).mpr h
  exact hh hx

private theorem conj_inside_root_of_outside_root {D : Set I} {k l i j : I}
    (hkl : k ≠ l) (hij : i ≠ j) (hk : k ∈ D) (hj : j ∉ D)
    (a b : A) : root k l hkl b * root i j hij a * (root k l hkl b)⁻¹ ∈ outside (A := A) D := by
  by_cases hl : l = i
  · subst l
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    let y := root k i hkl b
    let x := root i j hij a
    let z := root k j hkj (b * a)
    have hcom : EJClassTwoAngle.commutator y x = z := root_chain k i j hkl hij hkj b a
    have hChain : y * x = z * (x * y) := by
      rw [← hcom]
      unfold EJClassTwoAngle.commutator
      group
    have he : y * x * y⁻¹ = z * x := by rw [hChain]; group
    change y * x * y⁻¹ ∈ outside (A := A) D
    rw [he]
    exact Subgroup.mul_mem _ (outside_of_root hkj hj (b * a)) (outside_of_root hij hj a)
  · have hjk : j ≠ k := fun h => hj (h.symm ▸ hk)
    rw [(root_commute k l i j hkl hij hl hjk b a).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact outside_of_root hij hj a

theorem conj_inside_root_of_outside {D : Set I} {k l : I}
    (hkl : k ≠ l) (hk : k ∈ D) (b : A) {x : G} (hx : x ∈ outside (A := A) D) :
    root k l hkl b * x * (root k l hkl b)⁻¹ ∈ outside (A := A) D := by
  apply conj_mem_closure_of_generators _ (root k l hkl b) _ hx
  rintro _ ⟨i, j, hij, hj, a, rfl⟩
  exact conj_inside_root_of_outside_root hkl hij hk hj a b

/-- The actual inside elementary subgroup normalizes the outside-root
subgroup. No condition on the coefficient ring besides being a ring. -/
theorem inside_le_normalizer_outside (D : Set I) :
    (diagonal (A := A) Dᶜ) ≤
      Subgroup.normalizer (↑(outside (A := A) D) : Set G) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨k, l, hkl, hk, _, b, rfl⟩
  change ¬ k ∉ D at hk
  classical
  have hk' : k ∈ D := not_not.mp hk
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · exact conj_inside_root_of_outside hkl hk' b
  · intro hx
    let g := root k l hkl b
    have hx' := conj_inside_root_of_outside hkl hk' (-b) hx
    rw [← root_inv] at hx'
    change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ outside (A := A) D at hx'
    rwa [show g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x by group] at hx'

variable [Fintype I] [DecidableEq I]

structure BinaryLift where
  hom : (Matrix I I (ZMod 2))ˣ →* G
  root_one : ∀ i j : I, ∀ hij : i ≠ j,
    hom (FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2)) =
      root i j hij (1 : A)
  conj_root : ∀ (σ : Equiv.Perm I) (i j : I) (hij : i ≠ j) (a : A),
    hom (ElementaryPermutationRoots.permUnits (A := ZMod 2) σ) * root i j hij a *
        (hom (ElementaryPermutationRoots.permUnits (A := ZMod 2) σ))⁻¹ =
          root (σ i) (σ j) (σ.injective.ne hij) a

variable (B : BinaryLift (I := I) (A := A) (G := G))

def BinaryLift.permutations : Permutations (I := I) (A := A) (G := G) :=
  Permutations.ofBinaryUnits B.hom B.root_one B.conj_root

theorem BinaryLift.root_norm (D : Set I) (i j : I) (hij : i ≠ j) (a : ZMod 2)
    (h : i ∈ D ∨ j ∉ D) :
    B.hom (FiniteMatrixSpecialization.transvectionUnit i j hij a) ∈
      Subgroup.normalizer (↑(outside (A := A) D) : Set G) := by
  rcases LinearShearDegrees.eq_zero_or_one a with rfl | rfl
  · rw [FiniteMatrixSpecialization.transvectionUnit_zero, map_one]
    exact Subgroup.one_mem _
  rw [B.root_one]
  rcases h with hi | hj
  · classical
    by_cases hj : j ∈ D
    · apply inside_le_normalizer_outside D
      exact Subgroup.subset_closure ⟨i, j, hij, (fun h => h hi),
        (fun h => h hj), (1 : A), rfl⟩
    · exact Subgroup.le_normalizer (outside_of_root hij hj (1 : A))
  · exact Subgroup.le_normalizer (outside_of_root hij hj (1 : A))

include B in
private theorem binary_root_subgroup_le_norm (D : Set I) (Q : Set (CorrectedCodeMatrixAction.elementary I (ZMod 2)))
    (hQ : ∀ q ∈ Q, ∃ (i j : I) (hij : i ≠ j) (a : ZMod 2),
      q = CorrectedCodeMatrixAction.root i j hij a ∧ (i ∈ D ∨ j ∉ D)) :
    (Subgroup.closure Q).map (CorrectedCodeMatrixAction.elementary I (ZMod 2)).subtype ≤
      (Subgroup.normalizer (↑(outside (A := A) D) : Set G)).comap B.hom := by
  rw [Subgroup.map_le_iff_le_comap]
  apply (Subgroup.closure_le _).mpr
  intro g hg
  obtain ⟨i, j, hij, a, rfl, ho⟩ := hQ g hg
  exact B.root_norm D i j hij a ho

private theorem binaryGL_units {J : Type} [Fintype J] [DecidableEq J]
    (M : (Matrix J J (ZMod 2))ˣ) : (binaryGL (A := ZMod 2) M).val = M := by
  apply Units.ext
  ext i j
  change scalarEmbedding (A := ZMod 2) (M.val i j) = M.val i j
  rcases LinearShearDegrees.eq_zero_or_one (M.val i j) with h | h <;> simp [h]

private theorem units_elementary {J : Type} [Fintype J] [DecidableEq J]
    (M : (Matrix J J (ZMod 2))ˣ) : M ∈ CorrectedCodeMatrixAction.elementary J (ZMod 2) := by
  rw [← binaryGL_units M]
  exact (binaryGL (A := ZMod 2) M).property

include B in
/-- A binary setwise stabilizer normalizes the actual root-generated
outside subgroup, with no factorization of the target group through matrices. -/
theorem binary_block_upper_normalizes (D : Set I) (M : (Matrix I I (ZMod 2))ˣ)
    (hZero : ∀ i ∉ D, ∀ j ∈ D, M.val i j = 0) :
    B.hom M ∈ Subgroup.normalizer (↑(outside (A := A) D) : Set G) := by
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
  let C' := TR * F.inv
  have hC' : C' * F.val = TR := by
    change (TR * F.inv) * F.val = TR
    rw [Matrix.mul_assoc, F.inv_val, Matrix.mul_one]
  obtain ⟨C, hC, hCe⟩ := ElementaryUpperBlock.unitsHom_mem_upper_image D C'
  obtain ⟨T', hT', hTe⟩ := ElementaryInsideBlock.unitInclusion_mem_inside_image D (units_elementary T)
  let F' := ElementaryDiagonalBlock.elementaryInclusion D ⟨F, units_elementary F⟩
  have hF' : F' ∈ ElementaryBlockColumns.diagonal D :=
    (ElementaryDiagonalBlock.elementaryInclusion_range D).le ⟨⟨F, units_elementary F⟩, rfl⟩
  have he : M = C.val * T'.val * F'.val := by
    apply Units.ext
    change M.val = C.val.val * T'.val.val * F'.val.val
    rw [hBlock, ← hT, ← hF]
    have hc : C.val.val = Matrix.reindexRingEquiv (ZMod 2) (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks 1 C' 0 1) := congrArg Units.val hCe
    have ht : T'.val.val = Matrix.reindexRingEquiv (ZMod 2) (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks T.val 0 0 1) := congrArg Units.val hTe
    have hf : F'.val.val = Matrix.reindexRingEquiv (ZMod 2) (Equiv.Set.sumCompl D)
        (Matrix.fromBlocks 1 0 0 F.val) := rfl
    rw [hc, ht, hf, ← map_mul, ← map_mul, Matrix.fromBlocks_multiply]
    simp only [one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [Matrix.fromBlocks_multiply]
    simp only [mul_one, one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hC']
  have hc : B.hom C.val ∈ Subgroup.normalizer (↑(outside (A := A) D) : Set G) := by
    apply binary_root_subgroup_le_norm B D _ _ ⟨C,hC,rfl⟩
    rintro _ ⟨i,j,hij,hi,hj,a,rfl⟩
    exact ⟨i,j,hij,a,rfl,Or.inr hj⟩
  have ht : B.hom T'.val ∈ Subgroup.normalizer (↑(outside (A := A) D) : Set G) := by
    apply binary_root_subgroup_le_norm B D _ _ ⟨T',hT',rfl⟩
    rintro _ ⟨i,j,hij,hi,hj,a,rfl⟩
    exact ⟨i,j,hij,a,rfl,Or.inl (by simpa using hi)⟩
  have hf : B.hom F'.val ∈ Subgroup.normalizer (↑(outside (A := A) D) : Set G) := by
    apply binary_root_subgroup_le_norm B D _ _ ⟨F',hF',rfl⟩
    rintro _ ⟨i,j,hij,hi,hj,a,rfl⟩
    exact ⟨i,j,hij,a,rfl,Or.inr hj⟩
  rw [he, map_mul, map_mul]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hc ht) hf

include B in
theorem binary_preserves_span_normalizes (D : Set I) (M : (Matrix I I (ZMod 2))ˣ)
    (h : ∀ v : I → ZMod 2, (∀ i ∉ D, v i = 0) →
      ∀ i ∉ D, (M.val *ᵥ v) i = 0) :
    B.hom M ∈ Subgroup.normalizer (↑(outside (A := A) D) : Set G) := by
  classical
  apply binary_block_upper_normalizes B D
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

/-- For any two binary changes of coordinates differing by an
automorphism preserving the reference span, the transported coordinate
subgroup is identical. Thus binary transport is independent of the
choice of change of coordinates. -/
theorem transported_outside_eq (D : Set I) (σ τ : (Matrix I I (ZMod 2))ˣ)
    (h : ∀ v : I → ZMod 2, (∀ i ∉ D, v i = 0) →
      ∀ i ∉ D, ((τ⁻¹ * σ).val *ᵥ v) i = 0) :
    (outside (A := A) D).map (MulAut.conj (B.hom σ)).toMonoidHom =
      (outside (A := A) D).map (MulAut.conj (B.hom τ)).toMonoidHom := by
  apply conjugate_images_eq_of_div
  have hNorm := binary_preserves_span_normalizes B D (τ⁻¹ * σ) h
  rw [map_mul, map_inv] at hNorm
  exact hNorm

private theorem subgroup_map_conj_mul {G : Type*} [Group G] (P : Subgroup G) (g h : G) :
    P.map (MulAut.conj (g * h)).toMonoidHom =
      (P.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  change (g * h) * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹
  group

/-- The actual group (P_U) does not depend on which coordinate set
and binary change of basis are used to represent the subspace (U). -/
theorem transported_outside_independent (D E : Set I) (M N : (Matrix I I (ZMod 2))ˣ)
    (h : (coordinateSpan D).map (linearOfUnit M).toLinearMap =
        (coordinateSpan E).map (linearOfUnit N).toLinearMap) :
    (outside (A := A) D).map (MulAut.conj (B.hom M)).toMonoidHom =
      (outside (A := A) E).map (MulAut.conj (B.hom N)).toMonoidHom := by
  classical
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite E
  obtain ⟨σ, hσ⟩ := perm_image_set_of_card (equal_coordinate_cards M N h)
  let S : (Matrix I I (ZMod 2))ˣ := permUnits σ
  have hS : (coordinateSpan D).map (linearOfUnit S).toLinearMap = coordinateSpan E := by
    rw [show S = permUnits σ from rfl, perm_map_coordinateSpan, hσ]
  have hTrans : ∀ v : Columns (I := I), (∀ i ∉ D, v i = 0) →
      ∀ i ∉ D, (((N * S)⁻¹ * M).val *ᵥ v) i = 0 := by
    intro v hv
    have ha : linearOfUnit M v ∈ (coordinateSpan E).map (linearOfUnit N).toLinearMap :=
      h ▸ (show linearOfUnit M v ∈ _ from ⟨v, hv, rfl⟩)
    obtain ⟨w, hw, he⟩ := ha
    have hw' : w ∈ (coordinateSpan D).map (linearOfUnit S).toLinearMap := hS ▸ hw
    obtain ⟨z, hz, hz'⟩ := hw'
    have hEq : linearOfUnit (N * S) z = linearOfUnit M v := by
      rw [linearOfUnit_mul]
      change linearOfUnit S z = w at hz'
      change linearOfUnit N w = linearOfUnit M v at he
      rw [hz', he]
    have hEq' : linearOfUnit ((N * S)⁻¹ * M) v = z := by
      rw [linearOfUnit_mul, ← hEq, linearOfUnit_inv_apply]
    rw [← linearOfUnit_apply, hEq']
    exact hz
  have h0 := transported_outside_eq B D M (N * S) hTrans
  rw [map_mul, subgroup_map_conj_mul, show B.hom S = B.permutations.lift σ from rfl,
    outside_map_permutation B.permutations, hσ] at h0
  exact h0

theorem representable_span (V : Submodule (ZMod 2) (Columns (I := I))) :
    ∃ (D : Set I) (M : (Matrix I I (ZMod 2))ˣ),
      (coordinateSpan D).map (linearOfUnit M).toLinearMap = V := by
  let b := JointCoordinateBasis.jointBasis V ⊥
  refine ⟨leftSet b, adaptedUnit b, ?_⟩
  rw [linearOfUnit_adaptedUnit, image_left]

/-- The actual root-generated stabilizers on coordinate subspaces
extend unambiguously to all binary subspaces. -/
def spanStabilizer (V : Submodule (ZMod 2) (Columns (I := I))) :
    Subgroup G :=
  let h := representable_span V
  (outside (A := A) h.choose).map (MulAut.conj (B.hom h.choose_spec.choose)).toMonoidHom

theorem spanStabilizer_eq_of_transport (V : Submodule (ZMod 2) (Columns (I := I)))
    (D : Set I) (M : (Matrix I I (ZMod 2))ˣ)
    (h : (coordinateSpan D).map (linearOfUnit M).toLinearMap = V) :
    spanStabilizer B V = (outside (A := A) D).map (MulAut.conj (B.hom M)).toMonoidHom := by
  unfold spanStabilizer
  exact transported_outside_independent B _ _ _ _
    ((representable_span V).choose_spec.choose_spec.trans h.symm)

omit [DecidableEq I] in
theorem commonSet_card {V W : Submodule (ZMod 2) (Columns (I := I))}
    (b : JointCoordinateBasis.JointBasis V W) [Fintype (commonSet b)] :
    Fintype.card (commonSet b) = b.common := by
  let e : commonSet b ≃ Fin b.common :=
    (Equiv.ofInjective (commonIndex b) (commonIndex_injective b)).symm
  exact (@Fintype.card_congr (commonSet b) (Fin b.common) inferInstance inferInstance e).trans
    (Fintype.card_fin _)

omit [DecidableEq I] in
theorem tupleSpan_leftSet {V W : Submodule (ZMod 2) (Columns (I := I))}
    (b : JointCoordinateBasis.JointBasis V W) :
    tupleSpan (commonSet b) (leftTuple b) = leftSet b := rfl

omit [DecidableEq I] in
theorem tupleSpan_rightSet {V W : Submodule (ZMod 2) (Columns (I := I))}
    (b : JointCoordinateBasis.JointBasis V W) :
    tupleSpan (commonSet b) (rightTuple b) = rightSet b := rfl

/-- Span inclusion reverses stabilizer inclusion. The proof uses one
actual joint reference basis, avoiding any arbitrary choices of coordinates. -/
theorem spanStabilizer_anti {V W : Submodule (ZMod 2) (Columns (I := I))} (h : V ≤ W) :
    spanStabilizer B W ≤ spanStabilizer B V := by
  let b := JointCoordinateBasis.jointBasis V W
  let M := adaptedUnit b
  have hV : spanStabilizer B V =
      (outside (A := A) (commonSet b)).map (MulAut.conj (B.hom M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b,
      image_common b, inf_eq_left.mpr h]
  have hW : spanStabilizer B W =
      (outside (A := A) (rightSet b)).map (MulAut.conj (B.hom M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b]
    exact image_right b
  rw [hV, hW]
  exact Subgroup.map_mono (outside_anti (fun _ hx => Or.inl hx))


local notation "CC" => AbstractTupleFixedGeometry.Complement

variable [CharP A 2]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exact §6.3 bound for arbitrary binary subspaces, on the
actual coordinate-independent stabilizer groups transported by the
manuscript's binary linear lift. -/
theorem arbitrary_projection_angle (U : G →* H ≃ₗᵢ[ℝ] H)
    (V W : Submodule (ZMod 2) (Columns (I := I))) (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2) :
    ‖(expectation U (spanStabilizer B V)).comp
      (expectation U (spanStabilizer B W)) - expectation U (spanStabilizer B (V ⊓ W))‖ ≤ 1 / 10000 := by
  classical
  by_cases hVle : V ≤ W
  · rw [inf_eq_left.mpr hVle]
    have h := fixed_anti U (spanStabilizer_anti B hVle)
    change ‖(fixed U (spanStabilizer B V)).starProjection.comp
      (fixed U (spanStabilizer B W)).starProjection -
      (fixed U (spanStabilizer B V)).starProjection‖ ≤ _
    rw [Submodule.starProjection_comp_starProjection_of_le h, sub_self, norm_zero]
    norm_num
  by_cases hWle : W ≤ V
  · rw [inf_eq_right.mpr hWle]
    let V' := fixed U (spanStabilizer B V)
    let W' := fixed U (spanStabilizer B W)
    have h : W' ≤ V' := fixed_anti U (spanStabilizer_anti B hWle)
    have hp : V'.starProjection.comp W'.starProjection = W'.starProjection := by
      ext x
      exact V'.starProjection_eq_self_iff.mpr (h (W'.starProjection_apply_mem x))
    change ‖V'.starProjection.comp W'.starProjection - W'.starProjection‖ ≤ _
    rw [hp, sub_self, norm_zero]
    norm_num
  let b := JointCoordinateBasis.jointBasis V W
  let D := commonSet b
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite (CC D)
  let M := adaptedUnit b
  let f := leftTuple b
  let g := rightTuple b
  have hCard : Fintype.card D + Fintype.card (CC D) = Fintype.card I := by
    let e : D ⊕ CC D ≃ I := Equiv.Set.sumCompl D
    simpa only [Fintype.card_sum] using
      @Fintype.card_congr (D ⊕ CC D) I inferInstance inferInstance e
  have hCommon : Fintype.card D ≤ 1 := by
    rw [commonSet_card b, b.common_dim]
    have hlt : V ⊓ W < V := lt_of_le_of_ne inf_le_left
      (fun h => hVle (h ▸ inf_le_right))
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hReal : (Fintype.card D : ℝ) + Fintype.card (CC D) = Fintype.card I := by
    exact_mod_cast hCard
  have hr' : (10 : ℝ) ^ (12 : ℕ) ≤ Fintype.card I := by exact_mod_cast hr
  have hCommon' : (Fintype.card D : ℝ) ≤ 1 := by exact_mod_cast hCommon
  have hSmall : (10 : ℝ) ^ (12 : ℕ) - 1 ≤ Fintype.card (CC D) := by
    linarith only [hReal, hr', hCommon']
  have hAngle := coordinate_operator_angle B.permutations U D f g (tuples_disjoint b) hSmall
    (by rw [Fintype.card_fin]; exact_mod_cast b.left_dim.trans hV)
    (by rw [Fintype.card_fin]; exact_mod_cast b.right_dim.trans hW)
  have hV' : spanStabilizer B V =
      (outside (A := A) (tupleSpan D f)).map (MulAut.conj (B.hom M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show tupleSpan D f = leftSet b from tupleSpan_leftSet b,
      show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b]
    exact image_left b
  have hW' : spanStabilizer B W =
      (outside (A := A) (tupleSpan D g)).map (MulAut.conj (B.hom M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show tupleSpan D g = rightSet b from tupleSpan_rightSet b,
      show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b]
    exact image_right b
  have hD' : spanStabilizer B (V ⊓ W) =
      (outside (A := A) D).map (MulAut.conj (B.hom M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b]
    exact image_common b
  rw [hV', hW', hD', expectation_angle_conj U]
  exact hAngle

end HaltingLCS.SpectralRoots.AbstractBinarySpanAngle
