module

public import Papers.LowTotalDegree.BCSHalting.AbstractSOSKazhdan
import Mathlib.Tactic

/-! The usual Kazhdan constant definition is enough for the general
SOS certificate: restrict to the complement of invariant vectors. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AbstractSOSKazhdan

open HilbertFixedProjection
open HaltingGroupWitness (Word value)
open PrimitiveGaussianCodes (RatCode ratValue)
open MatrixSOSEffectiveCertificate SlofstraSixRows
open scoped InnerProductSpace BigOperators Matrix MatrixOrder ComplexOrder

variable {I G : Type} [Group G]

/-- Usual Kazhdan constant condition, stated for unitary representations
with no nonzero invariant vector. -/
def KazhdanGap (gen : I → G) (κ : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ∀ (π : G →* (H ≃ₗᵢ[ℂ] H)),
      (∀ z : H, (∀ g, π g z = z) → z = 0) →
      ∀ ξ : H, ξ ≠ 0 → ∃ i, κ * ‖ξ‖ ≤ ‖π (gen i) ξ - ξ‖

theorem orthogonalGap_of_kazhdan {gen : I → G} {κ : ℝ} (hκ : KazhdanGap gen κ) :
    OrthogonalGap gen κ := by
  intro H _ _ _ π ξ hOrth hξ
  let U := fun g => (π g).toLinearIsometry
  let V := fixedSubspace U
  let K := Vᗮ
  have map_mem (g : G) {x : H} (hx : x ∈ K) : π g x ∈ K := by
    change x ∈ Vᗮ at hx
    change π g x ∈ Vᗮ
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    have hy' : π g y = y := (mem_fixedSubspace_iff U y).1 hy g
    change ⟪y, U g x⟫_ℂ = 0
    calc
      ⟪y, U g x⟫_ℂ = ⟪U g y, U g x⟫_ℂ := by rw [show U g y = y from hy']
      _ = 0 := ((U g).inner_map_map _ _).trans (hx y hy)
  let mapK (g : G) (x : K) : K := ⟨π g x, map_mem g x.property⟩
  have map_one_K (x : K) : mapK 1 x = x :=
    Subtype.ext (by change π 1 (x : H) = x; simp)
  have map_mul_K (g h : G) (x : K) : mapK (g * h) x = mapK g (mapK h x) :=
    Subtype.ext (by
      change π (g * h) (x : H) = π g (π h x)
      rw [map_mul]
      rfl)
  let rep (g : G) : K ≃ₗᵢ[ℂ] K :=
    { toFun := mapK g
      invFun := mapK g⁻¹
      left_inv := fun x => by rw [← map_mul_K, inv_mul_cancel, map_one_K]
      right_inv := fun x => by rw [← map_mul_K, mul_inv_cancel, map_one_K]
      map_add' := fun x y => Subtype.ext ((π g).map_add (x : H) y)
      map_smul' := fun c x => Subtype.ext ((π g).map_smul c (x : H))
      norm_map' := fun x => (π g).norm_map (x : H) }
  let ρ : G →* (K ≃ₗᵢ[ℂ] K) :=
    { toFun := rep
      map_one' := LinearIsometryEquiv.ext map_one_K
      map_mul' := fun g h => LinearIsometryEquiv.ext (map_mul_K g h) }
  have noFixed (x : K) (hx : ∀ g, ρ g x = x) : x = 0 := by
    apply Subtype.ext
    change (x : H) = 0
    have hV : (x : H) ∈ V :=
      (mem_fixedSubspace_iff U x).2 fun g => congrArg Subtype.val (hx g)
    have hK := (Submodule.mem_orthogonal V (x : H)).mp x.property
    exact inner_self_eq_zero.mp (hK x hV)
  let x : K := ⟨ξ, hOrth⟩
  have hx : x ≠ 0 := fun he => hξ (congrArg Subtype.val he)
  exact hκ K ρ noFixed x hx

open scoped Matrix.Norms.Frobenius in
/-- Literal effective commutator bound for a fixed finite generating family
and any total computable decider of the group's word problem. -/
theorem effectiveCommutator_of_kazhdan {k : ℕ} (gen : Fin k → G)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (κ : ℝ) (hκ : 0 < κ) (hGap : KazhdanGap gen κ)
    (decideIdentity : Word (Fin k) → Bool) (hdecComp : Computable decideIdentity)
    (hdec : ∀ w, decideIdentity w = true ↔ value gen w = 1) :
    ∃ C : ℕ, ∃ out : Word (Fin k) × PositiveCode → List (Word (Fin k)) × RatCode,
      Computable out ∧ ∀ a,
        (∀ r ∈ (out a).1, value gen r = 1) ∧ 0 < ratValue (out a).2 ∧
        ∀ (m : Type) [Fintype m] [DecidableEq m]
          (U : Fin k → unitary (Matrix m m ℂ)) (X : Matrix m m ℂ),
          (1 - Xᴴ * X).PosSemidef →
          (∀ r ∈ (out a).1, hsDistance (value U r) 1 ≤ (ratValue (out a).2 : ℝ)) →
          commutatorNorm (value U a.1) X ^ 2 ≤
            (C : ℝ) * (∑ i, commutatorNorm (U i) X ^ 2) + (ratValue a.2.val : ℝ) :=
  effectiveCommutator gen hgen κ hκ (orthogonalGap_of_kazhdan hGap)
    decideIdentity hdecComp hdec

end Papers.LowTotalDegree.BCSHalting.AbstractSOSKazhdan
