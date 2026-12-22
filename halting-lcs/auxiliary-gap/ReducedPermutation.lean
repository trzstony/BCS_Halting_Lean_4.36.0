import AuxiliaryPermutationCommutant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

namespace HaltingLCS.AuxiliaryGap

open Matrix Finset LinearIsometryEquiv
open scoped BigOperators InnerProductSpace

noncomputable section

variable {J : Type} [Fintype J]

abbrev E (J : Type) [Fintype J] := EuclideanSpace ℂ J

def ones : E J := WithLp.toLp 2 (fun _ : J => 1)

def meanZero (J : Type) [Fintype J] : Submodule ℂ (E J) :=
  (ℂ ∙ (ones : E J))ᗮ

abbrev Reduced (J : Type) [Fintype J] := ↥(meanZero J)

theorem mem_meanZero (x : E J) :
    x ∈ meanZero J ↔ ∑ j, x j = 0 := by
  unfold meanZero
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  change (∑ j, inner ℂ ((ones : E J) j) (x j)) = 0 ↔ _
  simp [ones, RCLike.inner_apply]

theorem reduced_dim [Nonempty J] :
    Module.finrank ℂ (Reduced J) = Fintype.card J - 1 := by
  have h1 : (ones : E J) ≠ 0 := by
    intro h
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    have he := congrArg (fun x : E J => x j) h
    exact one_ne_zero he
  have hCard : Module.finrank ℂ (E J) = Fintype.card J := finrank_euclideanSpace
  have h := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ (ones : E J))
  rw [finrank_span_singleton h1, hCard] at h
  change 1 + Module.finrank ℂ (Reduced J) = Fintype.card J at h
  omega

def permIso (s : Equiv.Perm J) : E J ≃ₗᵢ[ℂ] E J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ s

theorem permIso_apply (s : Equiv.Perm J) (x : E J) (i : J) :
    permIso s x i = x (s.symm i) := rfl

theorem permIso_symm (s : Equiv.Perm J) : (permIso s).symm = permIso s.symm :=
  LinearIsometryEquiv.piLpCongrLeft_symm s

theorem permIso_preserves (s : Equiv.Perm J) (x : E J) (hx : x ∈ meanZero J) :
    permIso s x ∈ meanZero J := by
  rw [mem_meanZero] at hx ⊢
  simp_rw [permIso_apply]
  rw [Equiv.sum_comp s.symm, hx]

def reducedIso (s : Equiv.Perm J) : Reduced J ≃ₗᵢ[ℂ] Reduced J :=
  { toLinearEquiv :=
      { toFun := fun x => ⟨permIso s x, permIso_preserves s x x.property⟩
        invFun := fun x => ⟨permIso s.symm x, permIso_preserves s.symm x x.property⟩
        left_inv := fun x => Subtype.ext (show permIso s.symm (permIso s x) = (x : E J) by
          rw [← permIso_symm, symm_apply_apply])
        right_inv := fun x => Subtype.ext (show permIso s (permIso s.symm x) = (x : E J) by
          rw [← permIso_symm, apply_symm_apply])
        map_add' := fun x y => Subtype.ext (_root_.map_add (permIso s) (x : E J) (y : E J))
        map_smul' := fun c x => Subtype.ext (map_smul (permIso s) c (x : E J)) }
    norm_map' := fun x => (permIso s).norm_map (x : E J) }

@[simp] theorem reducedIso_coe (s : Equiv.Perm J) (x : Reduced J) :
    ((reducedIso s x : Reduced J) : E J) = permIso s x := rfl

def reducedRep : Equiv.Perm J →* (Reduced J ≃ₗᵢ[ℂ] Reduced J) where
  toFun := reducedIso
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext i
    rfl
  map_mul' s t := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext i
    rfl

theorem meanZero_map (s : Equiv.Perm J) :
    (meanZero J).map (permIso s).toLinearEquiv.toLinearMap = meanZero J := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact permIso_preserves s y hy
  · intro hx
    refine ⟨(permIso s).symm x, ?_, (permIso s).apply_symm_apply x⟩
    rw [permIso_symm]
    exact permIso_preserves s.symm x hx

theorem meanZero_proj_commute (s : Equiv.Perm J) (x : E J) :
    (meanZero J).starProjection (permIso s x) = permIso s ((meanZero J).starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (permIso_preserves s _ ((meanZero J).starProjection_apply_mem x))
  intro w hw
  have hpre : (permIso s).symm w ∈ meanZero J := by
    rw [permIso_symm]
    exact permIso_preserves s.symm w hw
  calc
    _ = inner ℂ (permIso s (x - (meanZero J).starProjection x))
          (permIso s ((permIso s).symm w)) := by rw [apply_symm_apply, _root_.map_sub]
    _ = inner ℂ (x - (meanZero J).starProjection x) ((permIso s).symm w) :=
      (permIso s).inner_map_map _ _
    _ = 0 := (meanZero J).starProjection_inner_eq_zero x _ hpre

def extendZero (L : Reduced J →ₗ[ℂ] Reduced J) : E J →ₗ[ℂ] E J :=
  (meanZero J).subtype.comp (L.comp (meanZero J).orthogonalProjectionOnto.toLinearMap)

theorem extendZero_agrees (L : Reduced J →ₗ[ℂ] Reduced J) (x : Reduced J) :
    extendZero L x = L x := by
  change (L ((meanZero J).orthogonalProjectionOnto x) : E J) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem extendZero_commutes (L : Reduced J →ₗ[ℂ] Reduced J) (s : Equiv.Perm J)
    (h : ∀ x, L (reducedIso s x) = reducedIso s (L x)) (x : E J) :
    extendZero L (permIso s x) = permIso s (extendZero L x) := by
  let P := (meanZero J).orthogonalProjectionOnto
  have he : P (permIso s x) = reducedIso s (P x) :=
    Subtype.ext (meanZero_proj_commute s x)
  change (L (P (permIso s x)) : E J) = permIso s (L (P x) : E J)
  rw [he, h, reducedIso_coe]

variable [DecidableEq J] {G : Type} [Group G] (σ : G →* Equiv.Perm J)

theorem permutation_invariant_matrix (L : Reduced J →ₗ[ℂ] Reduced J)
    (h : ∀ g x, L (reducedIso (σ g) x) = reducedIso (σ g) (L x)) :
    let b := (EuclideanSpace.basisFun J ℂ).toBasis
    let X := LinearMap.toMatrix b b (extendZero L)
    ∀ g i j, X (σ g i) (σ g j) = X i j := by
  dsimp only
  intro g i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rw [← EuclideanSpace.piLpCongrLeft_single (σ g)]
  change (extendZero L (permIso (σ g) (EuclideanSpace.single j 1))) (σ g i) = _
  rw [extendZero_commutes L (σ g) (h g), permIso_apply, Equiv.symm_apply_apply]

/-- The commutant of the reduced complex action consists of scalars. -/
theorem reduced_commutant_scalar (i j : J) (hij : i ≠ j)
    (hTrans : ∀ a b c d : J, a ≠ b → c ≠ d → ∃ g, σ g a = c ∧ σ g b = d)
    (L : Reduced J →ₗ[ℂ] Reduced J)
    (h : ∀ g x, L (reducedIso (σ g) x) = reducedIso (σ g) (L x)) :
    ∃ c : ℂ, L = c • LinearMap.id := by
  let b := (EuclideanSpace.basisFun J ℂ).toBasis
  let X := LinearMap.toMatrix b b (extendZero L)
  refine ⟨X i i - X i j, LinearMap.ext fun x => Subtype.ext ?_⟩
  apply WithLp.ofLp_injective
  funext k
  have hmul := LinearMap.toMatrix_mulVec_repr b b (extendZero L) (x : E J)
  have hvec := HaltingLCS.CenterWalk.permutation_commutant_reduced_scalar σ i j hij
    hTrans X (permutation_invariant_matrix σ L h) (fun k => (x : E J) k)
    ((mem_meanZero (x : E J)).mp x.property)
  have he := congrFun hmul k
  change (X *ᵥ fun k => (x : E J) k) k = (extendZero L (x : E J)) k at he
  rw [extendZero_agrees] at he
  exact he.symm.trans (congrFun hvec k)

end

end HaltingLCS.AuxiliaryGap
