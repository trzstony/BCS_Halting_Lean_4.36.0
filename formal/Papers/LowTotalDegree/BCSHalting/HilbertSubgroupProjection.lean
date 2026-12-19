module

public import Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-! Fixed-space geometry of an exact unitary action. Conjugation of a
subgroup transports both its fixed subspace and its orthogonal
projection. In particular, normalizing a subgroup commutes with its
projection, and the projection preserves orthogonality against the
other block's fixed space in the required two-block argument. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection

open scoped InnerProductSpace

variable {G 𝕜 H : Type*} [Group G] [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable (U : G →* H ≃ₗᵢ[𝕜] H)

theorem act_mul (g h : G) (x : H) : U (g * h) x = U g (U h x) := by
  rw [map_mul]
  rfl

theorem act_conj (g h : G) (x : H) : U (g * h * g⁻¹) (U g x) = U g (U h x) := by
  rw [← act_mul, ← act_mul]
  congr 1
  group

def fixed (P : Subgroup G) : Submodule 𝕜 H where
  carrier := {x | ∀ g ∈ P, U g x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hx hy := fun g hg => by rw [map_add, hx g hg, hy g hg]
  smul_mem' c x hx := fun g hg => by rw [map_smul, hx g hg]

theorem mem_fixed (P : Subgroup G) (x : H) : x ∈ fixed U P ↔ ∀ g ∈ P, U g x = x := Iff.rfl

theorem fixed_anti {P Q : Subgroup G} (h : P ≤ Q) : fixed U Q ≤ fixed U P := by
  intro x hx g hg
  exact hx g (h hg)

theorem fixed_isClosed (P : Subgroup G) : IsClosed (fixed U P : Set H) := by
  have h : (fixed U P : Set H) = ⋂ g : P, {x : H | U g.val x = x} := by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun hx g => hx g.val g.property, fun hx g hg => hx ⟨g, hg⟩⟩
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (U g.val).continuous continuous_id

instance [CompleteSpace H] (P : Subgroup G) : (fixed U P).HasOrthogonalProjection := by
  let _ : CompleteSpace (fixed U P) := (fixed_isClosed U P).completeSpace_coe
  infer_instance

/-- Point stabilizer for the given exact action, used to combine
invariance under generators or two subgroups. -/
def stabilizer (x : H) : Subgroup G where
  carrier := {g | U g x = x}
  one_mem' := by
    change U 1 x = x
    rw [map_one]
    rfl
  mul_mem' {g h} hg hh := by
    change U g x = x at hg
    change U h x = x at hh
    change U (g * h) x = x
    rw [act_mul, hh, hg]
  inv_mem' {g} hg := by
    change U g x = x at hg
    change U g⁻¹ x = x
    apply (U g).injective
    rw [← act_mul, mul_inv_cancel, map_one, hg]
    rfl

theorem fixed_comp_top {G' : Type*} [Group G'] (f : G' →* G) :
    fixed (U.comp f) ⊤ = fixed U f.range := by
  ext x
  constructor
  · intro h y hy
    obtain ⟨g, rfl⟩ := hy
    exact h g (Subgroup.mem_top g)
  · intro h g _
    exact h (f g) ⟨g, rfl⟩

theorem fixed_le_stabilizer (P : Subgroup G) (x : H) :
    x ∈ fixed U P ↔ P ≤ stabilizer U x := Iff.rfl

theorem fixed_sup (P Q : Subgroup G) : fixed U (P ⊔ Q) = fixed U P ⊓ fixed U Q := by
  ext x
  rw [Submodule.mem_inf, fixed_le_stabilizer, fixed_le_stabilizer, fixed_le_stabilizer, sup_le_iff]

theorem fixed_closure (s : Set G) (x : H) :
    x ∈ fixed U (Subgroup.closure s) ↔ ∀ g ∈ s, U g x = x := by
  rw [fixed_le_stabilizer, Subgroup.closure_le]
  rfl

/-- Exact fixed-space transport under conjugation of the subgroup. -/
theorem fixed_map_conj (P : Subgroup G) (g : G) :
    (fixed U P).map (U g).toLinearEquiv.toLinearMap =
      fixed U (P.map (MulAut.conj g).toMonoidHom) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    intro h hh
    obtain ⟨k, hk, rfl⟩ := hh
    change U (g * k * g⁻¹) (U g y) = U g y
    rw [act_conj, (mem_fixed U P y).1 hy k hk]
  · intro hx
    refine ⟨(U g).symm x, ?_, (U g).apply_symm_apply x⟩
    intro k hk
    apply (U g).injective
    rw [← act_conj, (U g).apply_symm_apply]
    exact (mem_fixed U _ x).1 hx _ ⟨k, hk, rfl⟩

def expectation [CompleteSpace H] (P : Subgroup G) : H →L[𝕜] H :=
  (fixed U P).starProjection

/-- Orthogonal projection covariance with no finite-dimensional
hypothesis on the representation space. -/
theorem expectation_covariance [CompleteSpace H] (P : Subgroup G) (g : G) (x : H) :
    U g (expectation U P x) = expectation U (P.map (MulAut.conj g).toMonoidHom) (U g x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← fixed_map_conj]
    exact ⟨expectation U P x, ((fixed U P).orthogonalProjectionOnto x).2, rfl⟩
  · intro y hy
    rw [← fixed_map_conj] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    change ⟪U g x - U g (expectation U P x), U g z⟫_𝕜 = 0
    rw [← map_sub, LinearIsometryEquiv.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero x z hz

theorem expectation_normalizer [CompleteSpace H] (P : Subgroup G) (g : G)
    (hg : g ∈ Subgroup.normalizer (P : Set G)) (x : H) :
    U g (expectation U P x) = expectation U P (U g x) := by
  have he : P.map (MulAut.conj g).toMonoidHom = P :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  rw [expectation_covariance U P g x, he]

theorem orthogonal_preserved_by_normalizer [CompleteSpace H] (P : Subgroup G) (g : G)
    (hg : g ∈ Subgroup.normalizer (P : Set G)) {x : H} (hx : x ∈ (fixed U P)ᗮ) :
    U g x ∈ (fixed U P)ᗮ := by
  rw [← (fixed U P).ker_starProjection] at hx ⊢
  have hZero : expectation U P x = 0 := LinearMap.mem_ker.mp hx
  apply LinearMap.mem_ker.mpr
  change expectation U P (U g x) = 0
  rw [← expectation_normalizer U P g hg, hZero, map_zero]

/-- The projected average remains orthogonal to the complementary
block's fixed vectors. This is the geometric input allowing the
Kazhdan estimate to be applied after upper-block projection. -/
theorem projected_orthogonal_of_normalizes [CompleteSpace H] (P Q : Subgroup G)
    (hNorm : Q ≤ Subgroup.normalizer (P : Set G)) (x : H)
    (hx : x ∈ (fixed U (P ⊔ Q))ᗮ) : expectation U P x ∈ (fixed U Q)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).2
  intro y hy
  have hP : expectation U P y ∈ fixed U P := ((fixed U P).orthogonalProjectionOnto y).2
  have hQ : expectation U P y ∈ fixed U Q := by
    apply (mem_fixed U Q _).2
    intro g hg
    rw [expectation_normalizer U P g (hNorm hg), (mem_fixed U Q y).1 hy g hg]
  have hPQ : expectation U P y ∈ fixed U (P ⊔ Q) := by
    rw [fixed_sup]
    exact ⟨hP, hQ⟩
  change ⟪y, (fixed U P).starProjection x⟫_𝕜 = 0
  rw [← (fixed U P).inner_starProjection_left_eq_right]
  exact (Submodule.mem_orthogonal _ _).1 hx _ hPQ

/-- Conjugating all three pointwise-fixer subgroups preserves the exact
operator-norm angle, even in infinite-dimensional Hilbert spaces. -/
theorem expectation_angle_conj [CompleteSpace H] (P Q D : Subgroup G) (g : G) :
    ‖(expectation U (P.map (MulAut.conj g).toMonoidHom)).comp
        (expectation U (Q.map (MulAut.conj g).toMonoidHom)) -
          expectation U (D.map (MulAut.conj g).toMonoidHom)‖ =
      ‖(expectation U P).comp (expectation U Q) - expectation U D‖ := by
  let T := (expectation U P).comp (expectation U Q) - expectation U D
  let T' := (expectation U (P.map (MulAut.conj g).toMonoidHom)).comp
    (expectation U (Q.map (MulAut.conj g).toMonoidHom)) -
      expectation U (D.map (MulAut.conj g).toMonoidHom)
  have hCov (x : H) : T' (U g x) = U g (T x) := by
    change expectation U (P.map (MulAut.conj g).toMonoidHom)
        (expectation U (Q.map (MulAut.conj g).toMonoidHom) (U g x)) -
      expectation U (D.map (MulAut.conj g).toMonoidHom) (U g x) =
      U g (expectation U P (expectation U Q x) - expectation U D x)
    rw [← expectation_covariance, ← expectation_covariance, ← expectation_covariance, map_sub]
  have hCovNorm (x : H) : ‖T' (U g x)‖ = ‖T x‖ := by
    rw [hCov, LinearIsometryEquiv.norm_map]
  change ‖T'‖ = ‖T‖
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound T' (norm_nonneg T)
    intro y
    obtain ⟨x, rfl⟩ := (U g).surjective y
    rw [hCovNorm, LinearIsometryEquiv.norm_map]
    exact T.le_opNorm x
  · apply ContinuousLinearMap.opNorm_le_bound T (norm_nonneg T')
    intro x
    rw [← hCovNorm x, ← LinearIsometryEquiv.norm_map (U g) x]
    exact T'.le_opNorm (U g x)

end Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
