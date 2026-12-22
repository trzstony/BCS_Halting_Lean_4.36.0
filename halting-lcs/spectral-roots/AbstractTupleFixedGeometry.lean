import AbstractColumnStabilizer
import AbstractColumnMean
import Papers.LowTotalDegree.BCSHalting.ColumnInvariantProjections
import Papers.LowTotalDegree.BCSHalting.ElementaryPermutationRoots
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic

/-! Coordinate angle geometry for the actual root subgroups of §6.3.
The binary permutation lift is the restriction of the manuscript’s Λ
hypothesis. The swap identity makes pointwise membership a theorem, not
an additional stabilizer assumption. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.AbstractTupleFixedGeometry

open Papers.LowTotalDegree.BCSHalting
open RootSystem AbstractColumnStabilizer HilbertSubgroupProjection FixedSpanPermutationOrbit
  FixedSpanAngleAveraging
open scoped InnerProductSpace BigOperators

variable {I A G K L H : Type}

abbrev Complement (D : Set I) := {i : I // i ∉ D}

def liftPerm (D : Set I) : Equiv.Perm (Complement D) →* Equiv.Perm I := by
  classical
  exact Equiv.Perm.ofSubtype

theorem liftPerm_apply_mem (D : Set I) (σ : Equiv.Perm (Complement D)) (i : Complement D) :
    liftPerm D σ i.val = (σ i).val := by
  classical
  exact Equiv.Perm.ofSubtype_apply_coe σ i

theorem liftPerm_apply_fixed (D : Set I) (σ : Equiv.Perm (Complement D)) (i : I) (hi : i ∈ D) :
    liftPerm D σ i = i := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_not_mem σ (fun h => h hi)

theorem liftPerm_image_fixed (D : Set I) (σ : Equiv.Perm (Complement D)) :
    liftPerm D σ '' D = D := by
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa only [liftPerm_apply_fixed D σ j hj] using hj
  · intro hi
    exact ⟨i, hi, liftPerm_apply_fixed D σ i hi⟩

def tupleSpan (D : Set I) (f : K ↪ Complement D) : Set I :=
  D ∪ Set.range (fun a => (f a).val)

theorem liftPerm_image_tupleSpan (D : Set I) (f g : K ↪ Complement D)
    (σ : Equiv.Perm (Complement D)) (h : ∀ a, σ (f a) = g a) :
    liftPerm D σ '' tupleSpan D f = tupleSpan D g := by
  rw [tupleSpan, tupleSpan, Set.image_union, liftPerm_image_fixed]
  congr 1
  ext i
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, by rw [liftPerm_apply_mem, h]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(f a).val, ⟨a, rfl⟩, by rw [liftPerm_apply_mem, h]⟩

variable [Ring A] [Group G] [RootSystem I A G]

structure Permutations [DecidableEq I] where
  lift : Equiv.Perm I →* G
  swap_eq : ∀ (i j : I) (hij : i ≠ j),
    lift (Equiv.swap i j) = root i j hij (1 : A) * root j i hij.symm (1 : A) * root i j hij (1 : A)
  conj_root : ∀ (σ : Equiv.Perm I) (i j : I) (hij : i ≠ j) (a : A),
    lift σ * root i j hij a * (lift σ)⁻¹ = root (σ i) (σ j) (σ.injective.ne hij) a

variable [DecidableEq I]

omit [DecidableEq I] in
theorem diagonal_root_mem {D : Set I} {i j : I}
    (hij : i ≠ j) (hi : i ∉ D) (hj : j ∉ D) (a : A) :
    root i j hij a ∈ diagonal (A := A) D := Subgroup.subset_closure ⟨i, j, hij, hi, hj, a, rfl⟩

variable (P : Permutations (I := I) (A := A) (G := G))

theorem perm_swap_in_diagonal {D : Set I} {i j : I} (hij : i ≠ j)
    (hi : i ∉ D) (hj : j ∉ D) :
    P.lift (Equiv.swap i j) ∈ diagonal (A := A) D := by
  have he : P.lift (Equiv.swap i j) =
      root i j hij (1 : A) * root j i hij.symm (1 : A) * root i j hij (1 : A) := P.swap_eq i j hij
  rw [he]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (diagonal_root_mem hij hi hj (1 : A))
    (diagonal_root_mem hij.symm hj hi (1 : A))) (diagonal_root_mem hij hi hj (1 : A))

variable [Fintype I]

/-- Restrict the binary linear lift to permutation units. Over F₂,
the binary general and special linear groups coincide; the input
specifies precisely their use in §6.3. -/
def Permutations.ofBinaryUnits
    (Λ : (Matrix I I (ZMod 2))ˣ →* G)
    (hRoot : ∀ (i j : I) (hij : i ≠ j),
      Λ (FiniteMatrixSpecialization.transvectionUnit i j hij (1 : ZMod 2)) =
        root i j hij (1 : A))
    (hConj : ∀ (σ : Equiv.Perm I) (i j : I) (hij : i ≠ j) (a : A),
      Λ (ElementaryPermutationRoots.permUnits (A := ZMod 2) σ) * root i j hij a *
        (Λ (ElementaryPermutationRoots.permUnits (A := ZMod 2) σ))⁻¹ =
          root (σ i) (σ j) (σ.injective.ne hij) a) :
    Permutations (I := I) (A := A) (G := G) where
  lift := Λ.comp ElementaryPermutationRoots.permUnits
  conj_root := hConj
  swap_eq i j hij := by
    change Λ (ElementaryPermutationRoots.permUnits (A := ZMod 2) (Equiv.swap i j)) = _
    rw [ElementaryPermutationRoots.swap_eq_roots i j hij, map_mul, map_mul,
      hRoot, hRoot]

/-- Complement-supported permutations sit in the actual complementary
elementary block. -/
theorem perm_subtype_in_diagonal (D : Set I) [DecidablePred (· ∉ D)]
    (σ : Equiv.Perm {i : I // i ∉ D}) :
    P.lift (Equiv.Perm.ofSubtype σ) ∈ diagonal (A := A) D := by
  refine σ.swap_induction_on ?_ ?_
  · rw [map_one, map_one]
    exact Subgroup.one_mem _
  · intro τ i j hij hτ
    rw [map_mul, map_mul, Equiv.Perm.ofSubtype_swap_eq]
    exact Subgroup.mul_mem _ (perm_swap_in_diagonal P (fun h => hij (Subtype.ext h)) i.2 j.2) hτ

/-- A permutation fixing a coordinate span pointwise belongs to its
root-generated coordinate stabilizer. -/
theorem perm_pointwise_mem_outside (D : Set I) (σ : Equiv.Perm I)
    (h : ∀ i ∈ D, σ i = i) : P.lift σ ∈ outside (A := A) D := by
  classical
  have hRestrict (i : I) : σ i ∉ D ↔ i ∉ D := by
    constructor
    · intro hi hi'
      exact hi (by rw [h i hi']; exact hi')
    · intro hi hp
      have he : σ i = i := σ.injective (h (σ i) hp)
      exact hi (he ▸ hp)
  have he : Equiv.Perm.ofSubtype (σ.subtypePerm (p := fun i => i ∉ D) hRestrict) = σ := by
    apply Equiv.Perm.ofSubtype_subtypePerm
    intro i hi hm
    exact hi (h i hm)
  have hDiag := perm_subtype_in_diagonal P D (σ.subtypePerm (p := fun i => i ∉ D) hRestrict)
  rw [he] at hDiag
  rw [outside_eq_sup]
  exact (le_sup_left : (diagonal (A := A) D : Subgroup G) ≤ diagonal (A := A) D ⊔ upper (A := A) D) hDiag

omit [Fintype I] in
/-- Conjugating a root subgroup by a permutation gives the coordinate
subgroup of exactly the image span. -/
theorem outside_map_permutation (D : Set I) (σ : Equiv.Perm I) :
    (outside (A := A) D).map (MulAut.conj (P.lift σ)).toMonoidHom =
      outside (A := A) (σ '' D) := by
  unfold outside
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨i, j, hij, hj, a, rfl⟩, rfl⟩
    refine ⟨σ i, σ j, σ.injective.ne hij, ?_, a, ?_⟩
    · rintro ⟨y, hy, hyj⟩
      exact hj (σ.injective hyj ▸ hy)
    · exact P.conj_root σ i j hij a
  · rintro ⟨i, j, hij, hj, a, rfl⟩
    have hpre : σ.symm j ∉ D := fun hg => hj ⟨σ.symm j, hg, σ.apply_symm_apply j⟩
    have hpre' : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij
    refine ⟨root (σ.symm i) (σ.symm j) hpre' a,
      ⟨σ.symm i, σ.symm j, hpre', hpre, a, rfl⟩, ?_⟩
    change P.lift σ * root (σ.symm i) (σ.symm j) hpre' a * (P.lift σ)⁻¹ =
      root i j hij a
    rw [P.conj_root]
    congr 1 <;> simp only [Equiv.apply_symm_apply]

omit [Fintype I] in
theorem outside_tuple_map (D : Set I) (f g : K ↪ Complement D)
    (σ : Equiv.Perm (Complement D)) (h : ∀ a, σ (f a) = g a) :
    (outside (A := A) (tupleSpan D f)).map
      (MulAut.conj (P.lift (liftPerm D σ))).toMonoidHom = outside (A := A) (tupleSpan D g) := by
  rw [outside_map_permutation P, liftPerm_image_tupleSpan D f g σ h]

theorem pointwise_mem_outside_tuple (D : Set I) (f : K ↪ Complement D)
    (σ : Equiv.Perm (Complement D)) (h : ∀ a, σ (f a) = f a) :
    P.lift (liftPerm D σ) ∈ outside (A := A) (tupleSpan D f) := by
  apply perm_pointwise_mem_outside P
  intro i hi
  obtain hd | ⟨a, rfl⟩ := hi
  · exact liftPerm_apply_fixed D σ i hd
  · rw [liftPerm_apply_mem, h]

omit [Fintype I] in
theorem liftPerm_normalizes_outside (D : Set I) (σ : Equiv.Perm (Complement D)) :
    P.lift (liftPerm D σ) ∈
      Subgroup.normalizer (↑(outside (A := A) D) : Set (G)) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change (outside (A := A) D).map (MulAut.conj (P.lift (liftPerm D σ))).toMonoidHom = _
  rw [outside_map_permutation P, liftPerm_image_fixed]

omit [DecidableEq I] [Fintype I] in
theorem root_outside_tuple (D : Set I) (f : K ↪ Complement D)
    (i : I) (j : Complement D) (hij : i ≠ j.val) (h : ∀ a, f a ≠ j) (a : A) :
    root i j.val hij a ∈ outside (A := A) (tupleSpan D f) := by
  apply outside_of_root
  rintro (hd | ⟨b, hb⟩)
  · exact j.property hd
  · exact h b (Subtype.ext hb)

omit [DecidableEq I] [Fintype I] in
theorem column_le_outside_tuple (D : Set I) (f : K ↪ Complement D)
    (j : Complement D) (h : ∀ a, f a ≠ j) :
    (column (A := A) D j.val : Subgroup (G)) ≤ outside (A := A) (tupleSpan D f) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, hij, _, _, a, rfl⟩
  exact root_outside_tuple (A := A) D f i j hij h a

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

def permAction (D : Set I) (σ : Equiv.Perm (Complement D)) : H →ₗᵢ[ℝ] H :=
  (U (P.lift (liftPerm D σ))).toLinearIsometry

omit [Fintype I] in
theorem permAction_mul (D : Set I) (σ τ : Equiv.Perm (Complement D)) (x : H) :
    permAction P U D (σ * τ) x = permAction P U D σ (permAction P U D τ x) := by
  change U (P.lift (liftPerm D (σ * τ))) x =
    U (P.lift (liftPerm D σ)) (U (P.lift (liftPerm D τ)) x)
  rw [map_mul, map_mul, act_mul]

theorem permAction_fixes_base (D : Set I) (f₀ : K ↪ Complement D) (v : H)
    (hv : v ∈ fixed U (outside (A := A) (tupleSpan D f₀))) (σ : Equiv.Perm (Complement D))
    (hσ : ∀ a, σ (f₀ a) = f₀ a) : permAction P U D σ v = v :=
  (mem_fixed U _ _).mp hv _ (pointwise_mem_outside_tuple P D f₀ σ hσ)

variable [Finite K]
omit [Fintype I] in
theorem orbit_fixed (D : Set I) (f₀ f : K ↪ Complement D) (v : H)
    (hv : v ∈ fixed U (outside (A := A) (tupleSpan D f₀))) :
    orbit (permAction P U D) v f₀ f ∈ fixed U (outside (A := A) (tupleSpan D f)) := by
  let σ := transport f₀ f
  let p := P.lift (liftPerm D σ)
  have he := outside_tuple_map P D f₀ f σ (transport_spec f₀ f)
  rw [← he, ← fixed_map_conj]
  exact ⟨v, hv, rfl⟩

variable [CompleteSpace H]

omit [Fintype I] in
theorem orbit_orthogonal (D : Set I) (f₀ f : K ↪ Complement D) (v : H)
    (hv : v ∈ (fixed U (outside (A := A) D))ᗮ) :
    orbit (permAction P U D) v f₀ f ∈ (fixed U (outside (A := A) D))ᗮ :=
  orthogonal_preserved_by_normalizer U _ _
    (liftPerm_normalizes_outside P D (transport f₀ f)) hv

def columnAction (D : Set I) : ColumnInvariantProjections.ColumnAction
    (C := fun j : Complement D => ↥(column (A := A) D j.val)) (H := H) where
  act j g := U g.val
  fixed j := fixed U (column (A := A) D j.val)
  mem_fixed j x := by
    constructor
    · intro hx g
      exact (mem_fixed U _ x).mp hx g.val g.property
    · intro h g hg
      exact h ⟨g, hg⟩
  commute i j _ g h x := by
    rw [← act_mul, ← act_mul, (columns_commute D g.property h.property).eq]

omit [DecidableEq I] [Fintype I] in
theorem columns_projection_eq_upper (D : Set I) [Fintype (Complement D)] (x : H) :
    CommutingColumnProjections.project (ColumnInvariantProjections.family (columnAction (A := A) U D))
        Finset.univ x =
      expectation U (upper (A := A) D) x := by
  classical
  change _ = (fixed U (upper (A := A) D)).starProjection x
  apply ColumnInvariantProjections.project_columns_eq_fixed
  intro y
  rw [fixed_le_stabilizer, upper_eq_iSup_complement, iSup_le_iff]
  exact ⟨fun h j g => h j g.property, fun h j g hg => h j ⟨g, hg⟩⟩


omit [DecidableEq I] [Fintype I] in
/-- Disjoint tuples have orthogonal residuals relative to the actual
upper block. This part needs no permutation-lift hypothesis. -/
theorem disjoint_residual_orthogonal (D : Set I) [Fintype (Complement D)]
    (v : (K ↪ Complement D) → H)
    (hFix : ∀ f, v f ∈ fixed U (outside (A := A) (tupleSpan D f)))
    (f g : K ↪ Complement D) (hfg : ¬ overlap f g) :
    ⟪v f - expectation U (upper (A := A) D) (v f),
      v g - expectation U (upper (A := A) D) (v g)⟫_ℝ = 0 := by
  classical
  have hFixedColumn (f : K ↪ Complement D) (i : Complement D)
      (hi : ∀ a, f a ≠ i) :
      (ColumnInvariantProjections.family (columnAction (A := A) U D)).proj i (v f) = v f := by
    apply Submodule.starProjection_eq_self_iff.mpr
    intro g hg
    exact (mem_fixed U _ _).mp (hFix f) g (column_le_outside_tuple D f i hi hg)
  have h := CommutingColumnProjections.tuple_residual
    (ColumnInvariantProjections.family (columnAction (A := A) U D))
    f g hfg (v f) (v g) (hFixedColumn f) (hFixedColumn g)
  rwa [columns_projection_eq_upper U D, columns_projection_eq_upper U D] at h

omit [CompleteSpace H] in
/-- One common permutation gives the inner product of every disjoint pair. -/
theorem orbit_inner_disjoint [Finite L] (D : Set I) (f₀ f : K ↪ Complement D)
    (g₀ g : L ↪ Complement D) (v w : H)
    (hv : v ∈ fixed U (outside (A := A) (tupleSpan D f₀)))
    (hw : w ∈ fixed U (outside (A := A) (tupleSpan D g₀)))
    (h₀ : ¬ overlap f₀ g₀) (h : ¬ overlap f g) :
    ⟪orbit (permAction P U D) v f₀ f, orbit (permAction P U D) w g₀ g⟫_ℝ =
      ⟪v, w⟫_ℝ :=
  same_inner_of_disjoint (permAction P U D) (permAction_mul P U D) v w f₀ f g₀ g h₀ h
    (permAction_fixes_base P U D f₀ v hv) (permAction_fixes_base P U D g₀ w hw)

/-- The complementary block inherits the root relations literally.
Its root generators are all the generators of that subgroup. -/
instance diagonalRoots (D : Set I) :
    RootSystem (Complement D) A ↥(diagonal (G := G) (A := A) D) where
  root i j h a :=
    ⟨root i.val j.val (fun e => h (Subtype.ext e)) a,
      diagonal_root_mem _ i.property j.property a⟩
  root_zero i j h := Subtype.ext (root_zero i.val j.val (fun e => h (Subtype.ext e)))
  root_add i j h a b := Subtype.ext (root_add i.val j.val (fun e => h (Subtype.ext e)) a b)
  root_commute i j k l hij hkl hjk hli a b := by
    apply Subtype.ext
    exact (root_commute i.val j.val k.val l.val
      (fun e => hij (Subtype.ext e)) (fun e => hkl (Subtype.ext e))
      (fun e => hjk (Subtype.ext e)) (fun e => hli (Subtype.ext e)) a b).eq
  root_chain i j k hij hjk hik a b := Subtype.ext (root_chain i.val j.val k.val
    (fun e => hij (Subtype.ext e)) (fun e => hjk (Subtype.ext e))
    (fun e => hik (Subtype.ext e)) a b)
  generates := by
    let S : Subgroup G := diagonal (A := A) D
    apply Subgroup.map_injective S.subtype_injective
    rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
    congr 1
    ext g
    constructor
    · rintro ⟨_, ⟨i, j, hij, a, rfl⟩, rfl⟩
      exact ⟨i.val, j.val, fun e => hij (Subtype.ext e), i.property, j.property, a, rfl⟩
    · rintro ⟨i, j, hij, hi, hj, a, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, ⟨j, hj⟩, fun e => hij (congrArg Subtype.val e), a, rfl⟩, rfl⟩

omit [DecidableEq I] [Fintype I] [Finite K] in
theorem diagonal_allColumn_le_tuple (D : Set I) (f : K ↪ Complement D)
    (i : Complement D) (hf : ∀ a, f a ≠ i) :
    (allColumn (I := Complement D) (A := A) (G := ↥(diagonal (G := G) (A := A) D)) i).map
        (diagonal (G := G) (A := A) D).subtype ≤
      outside (A := A) (tupleSpan D f) := by
  rw [Subgroup.map_le_iff_le_comap]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, hj, a, rfl⟩
  exact root_outside_tuple D f j.val i (fun e => hj (Subtype.ext e)) hf a

variable [CharP A 2]

omit [DecidableEq I] [Fintype I] [Finite K] in
/-- The 16k/√m estimate for the average in the actual complementary
root group, using its intrinsic six rectangles. -/
theorem projected_actual_tuple_mean [Fintype K] (D : Set I)
    [Fintype (Complement D)] [Fintype (K ↪ Complement D)] [Nonempty (K ↪ Complement D)]
    (color : Complement D → Fin 3) (hSurj : Function.Surjective color)
    (v : (K ↪ Complement D) → H) (hNorm : ∀ f, ‖v f‖ ≤ 1)
    (hFix : ∀ f, v f ∈ fixed U (outside (A := A) (tupleSpan D f)))
    (hOrtho : ∀ f, v f ∈ (fixed U (outside (A := A) D))ᗮ)
    (hm : 0 < (Fintype.card (Complement D) : ℝ)) :
    ‖expectation U (upper (A := A) D) (tupleAverage v)‖ ≤
      16 * (Fintype.card K : ℝ) / Real.sqrt (Fintype.card (Complement D)) := by
  classical
  let S : Subgroup G := diagonal (A := A) D
  let U' := U.comp S.subtype
  let Q := expectation U (upper (A := A) D)
  have hAvgOrth : tupleAverage v ∈ (fixed U (outside (A := A) D))ᗮ := by
    unfold tupleAverage WeightedHilbertAngles.average
    apply Submodule.sum_mem
    intro f _
    exact Submodule.smul_mem _ _ (hOrtho f)
  have hQOrtho : Q (tupleAverage v) ∈ (fixed U' ⊤)ᗮ := by
    rw [fixed_comp_top, Subgroup.range_subtype]
    apply projected_orthogonal_of_normalizes U (upper (A := A) D) S
      (diagonal_le_normalizer_upper D)
    change tupleAverage v ∈ (fixed U (upper (A := A) D ⊔ diagonal (A := A) D))ᗮ
    rwa [sup_comm, ← outside_eq_sup]
  apply projected_mean_from_actual_columns (A := A) color hSurj U' v hNorm Q
    (fun x => (fixed U (upper (A := A) D)).norm_starProjection_apply_le x)
    (fun g x => expectation_normalizer U (upper (A := A) D) g.val
      (diagonal_le_normalizer_upper D g.property) x) hQOrtho hm
  intro i f hf g hg
  exact (mem_fixed U _ _).mp (hFix f) g.val
    (diagonal_allColumn_le_tuple D f i hf ⟨g, hg, rfl⟩)

private theorem exists_color {X : Type} [Fintype X] (h : 3 ≤ Fintype.card X) :
    ∃ color : X → Fin 3, Function.Surjective color := by
  let e := Fintype.equivFin X
  let color : X → Fin 3 := fun x => if hx : (e x).val < 3 then ⟨(e x).val, hx⟩ else 0
  refine ⟨color, fun i => ?_⟩
  let j : Fin (Fintype.card X) := ⟨i.val, i.isLt.trans_le h⟩
  refine ⟨e.symm j, ?_⟩
  apply Fin.ext
  simp [color, j, i.isLt]

include P in
/-- §6.3 for actual coordinate root subgroups at the stated rank.
The common span may be arbitrary, with the exact needed lower bound
on its complement. -/
theorem coordinate_operator_angle [Fintype K] [Fintype L] (D : Set I)
    [Fintype (Complement D)]
    (f₀ : K ↪ Complement D) (g₀ : L ↪ Complement D) (hDisjoint : ¬ overlap f₀ g₀)
    (hm : (10 : ℝ)^12 - 1 ≤ Fintype.card (Complement D))
    (hk : (Fintype.card K : ℝ) ≤ 2) (hl : (Fintype.card L : ℝ) ≤ 2) :
    ‖(expectation U (outside (A := A) (tupleSpan D f₀))).comp
        (expectation U (outside (A := A) (tupleSpan D g₀))) -
          expectation U (outside (A := A) D)‖ ≤ (1/10000 : ℝ) := by
  classical
  let _ := Fintype.ofFinite (K ↪ Complement D)
  let _ := Fintype.ofFinite (L ↪ Complement D)
  let _ : Nonempty (K ↪ Complement D) := ⟨f₀⟩
  let _ : Nonempty (L ↪ Complement D) := ⟨g₀⟩
  let V := fixed U (outside (A := A) (tupleSpan D f₀))
  let W := fixed U (outside (A := A) (tupleSpan D g₀))
  let E := fixed U (outside (A := A) D)
  let Q := fixed U (upper (A := A) D)
  have hEV : E ≤ V := fixed_anti U (outside_anti Set.subset_union_left)
  have hEW : E ≤ W := fixed_anti U (outside_anti Set.subset_union_left)
  have hmNum : (999999999999 : ℝ) ≤ Fintype.card (Complement D) := by
    simpa only [show (10 : ℝ)^12 - 1 = 999999999999 by norm_num] using hm
  have hmPos : (0 : ℝ) < Fintype.card (Complement D) := by linarith only [hmNum]
  have hmThree : 3 ≤ Fintype.card (Complement D) := by
    have hb : (3 : ℝ) ≤ Fintype.card (Complement D) := by linarith only [hmNum]
    exact_mod_cast hb
  obtain ⟨color, hSurj⟩ := exists_color hmThree
  apply operator_angle_from_tuple_geometry V W E Q hEV hEW hm hk hl
  intro v hv hvE w hw hwE hvN hwN
  let vf := orbit (permAction P U D) v f₀
  let wf := orbit (permAction P U D) w g₀
  have hvF (f : K ↪ Complement D) : vf f ∈ fixed U (outside (A := A) (tupleSpan D f)) :=
    orbit_fixed P U D f₀ f v hv
  have hwF (f : L ↪ Complement D) : wf f ∈ fixed U (outside (A := A) (tupleSpan D f)) :=
    orbit_fixed P U D g₀ f w hw
  have hvO (f : K ↪ Complement D) : vf f ∈ Eᗮ := orbit_orthogonal P U D f₀ f v hvE
  have hwO (f : L ↪ Complement D) : wf f ∈ Eᗮ := orbit_orthogonal P U D g₀ f w hwE
  have hvB (f : K ↪ Complement D) : ‖vf f‖ ≤ 1 := (orbit_norm _ _ _ _).le.trans hvN
  have hwB (f : L ↪ Complement D) : ‖wf f‖ ≤ 1 := (orbit_norm _ _ _ _).le.trans hwN
  exact ⟨vf, wf, hvB, hwB, disjoint_residual_orthogonal U D vf hvF,
    disjoint_residual_orthogonal U D wf hwF,
    projected_actual_tuple_mean U D color hSurj vf hvB hvF hvO hmPos,
    projected_actual_tuple_mean U D color hSurj wf hwB hwF hwO hmPos,
    fun f g hfg => orbit_inner_disjoint P U D f₀ f g₀ g v w hv hw hDisjoint hfg⟩

omit [DecidableEq I] [Fintype I] [Finite K] [CharP A 2] in
/-- For nested reference coordinate sets the projection product is
exactly the common invariant projection. -/
theorem nested_projection {D E : Set I} (h : D ⊆ E) :
    (expectation U (outside (A := A) D)).comp (expectation U (outside (A := A) E)) =
      expectation U (outside (A := A) D) ∧
    (expectation U (outside (A := A) E)).comp (expectation U (outside (A := A) D)) =
      expectation U (outside (A := A) D) := by
  let V := fixed U (outside (A := A) D)
  let W := fixed U (outside (A := A) E)
  have hVW : V ≤ W := fixed_anti U (outside_anti h)
  refine ⟨Submodule.starProjection_comp_starProjection_of_le hVW, ?_⟩
  ext x
  exact W.starProjection_eq_self_iff.mpr (hVW (V.starProjection_apply_mem x))

include P in
/-- The operator bound is retained under one simultaneous conjugation
of both fixed groups and the common fixed group. -/
theorem transported_coordinate_operator_angle [Fintype K] [Fintype L] (D : Set I)
    [Fintype (Complement D)]
    (f₀ : K ↪ Complement D) (g₀ : L ↪ Complement D) (hDisjoint : ¬ overlap f₀ g₀)
    (hm : (10 : ℝ)^12 - 1 ≤ Fintype.card (Complement D))
    (hk : (Fintype.card K : ℝ) ≤ 2) (hl : (Fintype.card L : ℝ) ≤ 2) (x : G) :
    ‖(expectation U ((outside (A := A) (tupleSpan D f₀)).map (MulAut.conj x).toMonoidHom)).comp
        (expectation U ((outside (A := A) (tupleSpan D g₀)).map (MulAut.conj x).toMonoidHom)) -
          expectation U ((outside (A := A) D).map (MulAut.conj x).toMonoidHom)‖ ≤
      (1/10000 : ℝ) := by
  rw [expectation_angle_conj]
  exact coordinate_operator_angle P U D f₀ g₀ hDisjoint hm hk hl

end HaltingLCS.SpectralRoots.AbstractTupleFixedGeometry
