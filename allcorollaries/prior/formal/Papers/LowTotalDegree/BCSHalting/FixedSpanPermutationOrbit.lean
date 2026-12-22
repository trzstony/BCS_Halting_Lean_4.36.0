module

public import Papers.LowTotalDegree.BCSHalting.FixedSpanAngleAveraging
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! The exact simultaneous permutation of two disjoint ordered spans.
This justifies that all disjoint pairs have the same inner product
when the two original vectors are fixed by their pointwise stabilizers. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.FixedSpanPermutationOrbit

open FixedSpanAngleAveraging
open scoped InnerProductSpace

variable {K L X H : Type*} [Finite K] [Finite L]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Finite K] [Finite L] in
private theorem sumEmbedding_inj (f : K ↪ X) (g : L ↪ X) (h : ¬ overlap f g) :
    Function.Injective (Sum.elim f g) := by
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (f.injective hab)
  · exact (h ⟨a, b, hab⟩).elim
  · exact (h ⟨b, a, hab.symm⟩).elim
  · exact congrArg Sum.inr (g.injective hab)

/-- One common permutation transports both disjoint ordered tuples. -/
theorem transport_pair (f₀ f : K ↪ X) (g₀ g : L ↪ X)
    (h₀ : ¬ overlap f₀ g₀) (h : ¬ overlap f g) :
    ∃ σ : Equiv.Perm X, (∀ a, σ (f₀ a) = f a) ∧ (∀ b, σ (g₀ b) = g b) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Sum.elim f₀ g₀) (Sum.elim f g)
    (sumEmbedding_inj f₀ g₀ h₀) (sumEmbedding_inj f g h)
  exact ⟨σ, fun a => hσ (Sum.inl a), fun b => hσ (Sum.inr b)⟩

def transport (f₀ f : K ↪ X) : Equiv.Perm X :=
  (Equiv.Perm.exists_extending_pair f₀ f f₀.injective f.injective).choose

theorem transport_spec (f₀ f : K ↪ X) (a : K) : transport f₀ f (f₀ a) = f a :=
  (Equiv.Perm.exists_extending_pair f₀ f f₀.injective f.injective).choose_spec a

def orbit (U : Equiv.Perm X → H →ₗᵢ[ℝ] H) (v : H) (f₀ f : K ↪ X) : H :=
  U (transport f₀ f) v

theorem orbit_norm (U : Equiv.Perm X → H →ₗᵢ[ℝ] H) (v : H) (f₀ f : K ↪ X) :
    ‖orbit U v f₀ f‖ = ‖v‖ := LinearIsometry.norm_map _ _

/-- The orbit vectors do not depend on the choice of transport, because
two transports differ by a permutation fixing the original tuple pointwise. -/
theorem orbit_of_transport (U : Equiv.Perm X → H →ₗᵢ[ℝ] H)
    (hMul : ∀ σ τ x, U (σ * τ) x = U σ (U τ x))
    (v : H) (f₀ f : K ↪ X) (hFix : ∀ σ, (∀ a, σ (f₀ a) = f₀ a) → U σ v = v)
    (σ : Equiv.Perm X) (hσ : ∀ a, σ (f₀ a) = f a) : orbit U v f₀ f = U σ v := by
  let τ := transport f₀ f
  have hτ (a : K) : τ (f₀ a) = f a := transport_spec f₀ f a
  have hFixPoint (a : K) : (τ⁻¹ * σ) (f₀ a) = f₀ a := by
    change τ.symm (σ (f₀ a)) = f₀ a
    rw [hσ, ← hτ, Equiv.symm_apply_apply]
  calc
    _ = U τ (U (τ⁻¹ * σ) v) := congrArg (U τ) (hFix _ hFixPoint).symm
    _ = U (τ * (τ⁻¹ * σ)) v := (hMul _ _ _).symm
    _ = _ := by rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- The inner product is constant over all disjoint pairs of orbit
vectors, because the same isometry transports the original two. -/
theorem same_inner_of_disjoint (U : Equiv.Perm X → H →ₗᵢ[ℝ] H)
    (hMul : ∀ σ τ x, U (σ * τ) x = U σ (U τ x))
    (v u : H) (f₀ f : K ↪ X) (g₀ g : L ↪ X)
    (h₀ : ¬ overlap f₀ g₀) (h : ¬ overlap f g)
    (hFixV : ∀ σ, (∀ a, σ (f₀ a) = f₀ a) → U σ v = v)
    (hFixU : ∀ σ, (∀ b, σ (g₀ b) = g₀ b) → U σ u = u) :
    ⟪orbit U v f₀ f, orbit U u g₀ g⟫_ℝ = ⟪v, u⟫_ℝ := by
  obtain ⟨σ, hv, hu⟩ := transport_pair f₀ f g₀ g h₀ h
  rw [orbit_of_transport U hMul v f₀ f hFixV σ hv,
    orbit_of_transport U hMul u g₀ g hFixU σ hu]
  exact LinearIsometry.inner_map_map _ _ _

end Papers.LowTotalDegree.BCSHalting.FixedSpanPermutationOrbit
