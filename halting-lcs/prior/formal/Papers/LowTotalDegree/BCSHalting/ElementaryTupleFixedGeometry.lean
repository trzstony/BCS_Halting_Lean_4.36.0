module

public import Papers.LowTotalDegree.BCSHalting.ElementaryBlockPermutations
public import Papers.LowTotalDegree.BCSHalting.ColumnInvariantProjections
public import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
import Mathlib.Tactic

/-! Actual matrix-subgroup geometry of the ordered tuple orbits in
§7. The permutations of the complement of a common coordinate span
transport its stabilizers, act isometrically on the two fixed-space
vectors, and preserve orthogonality to the common fixed space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryTupleFixedGeometry

open CorrectedCodeMatrixAction ElementaryPermutationRoots ElementaryBlockColumns
  ElementaryBlockPermutations HilbertSubgroupProjection FixedSpanPermutationOrbit
open scoped InnerProductSpace

variable {I A K H : Type}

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

variable [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]

theorem outside_tuple_map (D : Set I) (f g : K ↪ Complement D)
    (σ : Equiv.Perm (Complement D)) (h : ∀ a, σ (f a) = g a) :
    (outside (A := A) (tupleSpan D f)).map
      (MulAut.conj (permutation (liftPerm D σ))).toMonoidHom = outside (tupleSpan D g) := by
  rw [outside_map_permutation, liftPerm_image_tupleSpan D f g σ h]

theorem pointwise_mem_outside_tuple (D : Set I) (f : K ↪ Complement D)
    (σ : Equiv.Perm (Complement D)) (h : ∀ a, σ (f a) = f a) :
    permutation (A := A) (liftPerm D σ) ∈ outside (tupleSpan D f) := by
  apply perm_pointwise_mem_outside
  intro i hi
  obtain hd | ⟨a, rfl⟩ := hi
  · exact liftPerm_apply_fixed D σ i hd
  · rw [liftPerm_apply_mem, h]

theorem liftPerm_normalizes_outside (D : Set I) (σ : Equiv.Perm (Complement D)) :
    permutation (A := A) (liftPerm D σ) ∈
      Subgroup.normalizer (↑(outside (A := A) D) : Set (elementary I A)) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change (outside (A := A) D).map (MulAut.conj (permutation (liftPerm D σ))).toMonoidHom = _
  rw [outside_map_permutation, liftPerm_image_fixed]

omit [CharP A 2] in
theorem root_outside_tuple (D : Set I) (f : K ↪ Complement D)
    (i : I) (j : Complement D) (hij : i ≠ j.val) (h : ∀ a, f a ≠ j) (a : A) :
    root i j.val hij a ∈ outside (tupleSpan D f) := by
  apply outside_of_root
  rintro (hd | ⟨b, hb⟩)
  · exact j.property hd
  · exact h b (Subtype.ext hb)

omit [CharP A 2] in
theorem column_le_outside_tuple (D : Set I) (f : K ↪ Complement D)
    (j : Complement D) (h : ∀ a, f a ≠ j) :
    (column D j.val : Subgroup (elementary I A)) ≤ outside (tupleSpan D f) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, hij, _, _, a, rfl⟩
  exact root_outside_tuple D f i j hij h a

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : elementary I A →* H ≃ₗᵢ[ℝ] H)

def permAction (D : Set I) (σ : Equiv.Perm (Complement D)) : H →ₗᵢ[ℝ] H :=
  (U (permutation (liftPerm D σ))).toLinearIsometry

theorem permAction_mul (D : Set I) (σ τ : Equiv.Perm (Complement D)) (x : H) :
    permAction U D (σ * τ) x = permAction U D σ (permAction U D τ x) := by
  change U (permutation (liftPerm D (σ * τ))) x =
    U (permutation (liftPerm D σ)) (U (permutation (liftPerm D τ)) x)
  rw [map_mul, map_mul, act_mul]

theorem permAction_fixes_base (D : Set I) (f₀ : K ↪ Complement D) (v : H)
    (hv : v ∈ fixed U (outside (tupleSpan D f₀))) (σ : Equiv.Perm (Complement D))
    (hσ : ∀ a, σ (f₀ a) = f₀ a) : permAction U D σ v = v :=
  (mem_fixed U _ _).mp hv _ (pointwise_mem_outside_tuple D f₀ σ hσ)

variable [Finite K]
theorem orbit_fixed (D : Set I) (f₀ f : K ↪ Complement D) (v : H)
    (hv : v ∈ fixed U (outside (tupleSpan D f₀))) :
    orbit (permAction U D) v f₀ f ∈ fixed U (outside (tupleSpan D f)) := by
  let σ := transport f₀ f
  let p := permutation (A := A) (liftPerm D σ)
  have he := outside_tuple_map (A := A) D f₀ f σ (transport_spec f₀ f)
  rw [← he, ← fixed_map_conj]
  exact ⟨v, hv, rfl⟩

variable [CompleteSpace H]

theorem orbit_orthogonal (D : Set I) (f₀ f : K ↪ Complement D) (v : H)
    (hv : v ∈ (fixed U (outside D))ᗮ) :
    orbit (permAction U D) v f₀ f ∈ (fixed U (outside D))ᗮ :=
  orthogonal_preserved_by_normalizer U _ _
    (liftPerm_normalizes_outside D (transport f₀ f)) hv

def columnAction (D : Set I) : ColumnInvariantProjections.ColumnAction
    (C := fun j : Complement D => ↥(column (A := A) D j.val)) (H := H) where
  act j g := U g.val
  fixed j := fixed U (column D j.val)
  mem_fixed j x := by
    constructor
    · intro hx g
      exact (mem_fixed U _ x).mp hx g.val g.property
    · intro h g hg
      exact h ⟨g, hg⟩
  commute i j _ g h x := by
    rw [← act_mul, ← act_mul, (columns_commute D g.property h.property).eq]

omit [CharP A 2] in
theorem columns_projection_eq_upper (D : Set I) [Fintype (Complement D)] (x : H) :
    CommutingColumnProjections.project (ColumnInvariantProjections.family (columnAction U D))
        Finset.univ x =
      expectation U (upper D) x := by
  classical
  change _ = (fixed U (upper D)).starProjection x
  apply ColumnInvariantProjections.project_columns_eq_fixed
  intro y
  rw [fixed_le_stabilizer, upper_eq_iSup_complement, iSup_le_iff]
  exact ⟨fun h j g => h j g.property, fun h j g hg => h j ⟨g, hg⟩⟩

end Papers.LowTotalDegree.BCSHalting.ElementaryTupleFixedGeometry
