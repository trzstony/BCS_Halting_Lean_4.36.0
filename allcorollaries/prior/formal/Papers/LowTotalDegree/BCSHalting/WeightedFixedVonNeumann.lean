module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Tactic

/-! A standalone fixed-algebra closure lemma for a tracial Hilbert
representation. The operator condition is preservation of the fixed
vectors by a multiplier and its adjoint, not closure of the algebra. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedFixedVonNeumann

open ContinuousLinearMap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => H →L[ℂ] H

/-- The commutant of the star closure of any operator set is a von Neumann algebra. -/
def starCommutant (S : Set Op) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ S
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer ((StarSubalgebra.centralizer ℂ S : Set Op))) = _
    rw [StarSubalgebra.coe_centralizer, Set.centralizer_centralizer_centralizer]
    rfl

/-- The actual von Neumann algebra of ambient multipliers commuting
with the fixed-vector projection. -/
def projectionCommutant (A : VonNeumannAlgebra H) (P : Op) : VonNeumannAlgebra H :=
  starCommutant ((A.commutant : Set Op) ∪ {P})

theorem mem_projectionCommutant (A : VonNeumannAlgebra H)
    (P : Op) (hP : IsSelfAdjoint P) (a : Op) :
    a ∈ projectionCommutant A P ↔ a ∈ A ∧ P * a = a * P := by
  change a ∈ StarSubalgebra.centralizer ℂ ((A.commutant : Set Op) ∪ {P}) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h
    have hA : a ∈ A.commutant.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr
      (fun b hb => (h b (Or.inl hb)).1)
    rw [VonNeumannAlgebra.commutant_commutant] at hA
    exact ⟨hA, (h P (Or.inr rfl)).1⟩
  · rintro ⟨ha, hp⟩ b (hb | hb)
    · have ha' : a ∈ A.commutant.commutant := by
        rwa [VonNeumannAlgebra.commutant_commutant]
      exact ⟨VonNeumannAlgebra.mem_commutant_iff.mp ha' b hb,
        VonNeumannAlgebra.mem_commutant_iff.mp ha' (star b) (star_mem hb)⟩
    · have hbP : b = P := hb
      subst b
      exact ⟨hp, by rwa [hP.star_eq]⟩

/-- If a bounded operator and its adjoint preserve the range of a
self-adjoint idempotent, it commutes with that projection. -/
theorem commute_of_preserves_fixed (P a : Op) (hP : IsStarProjection P)
    (h : ∀ x : H, P x = x → P (a x) = a x)
    (hstar : ∀ x : H, P x = x → P ((star a) x) = (star a) x) :
    P * a = a * P := by
  have hp (x : H) : P (P x) = P x :=
    congrArg (fun T : Op => T x) hP.isIdempotentElem
  have ha : P * a * P = a * P :=
    ContinuousLinearMap.ext fun x => h (P x) (hp x)
  have ha' : P * star a * P = star a * P :=
    ContinuousLinearMap.ext fun x => hstar (P x) (hp x)
  have hAdj := congrArg (fun T : Op => star T) ha'
  rw [star_mul, star_mul, star_mul, star_star, hP.isSelfAdjoint.star_eq, ← mul_assoc] at hAdj
  exact hAdj.symm.trans ha

/-- In a concrete tracial Hilbert representation, let `ξ` be the vector
of the identity, and `P` the orthogonal projection onto fixed vectors.
Once multiplication by each fixed element and its adjoint preserves
the fixed vectors, the fixed elements are exactly a von Neumann
subalgebra. This theorem does not assume any closure of the fixed set. -/
theorem fixed_set_eq_projectionCommutant (A : VonNeumannAlgebra H) (P : Op)
    (hP : IsStarProjection P) (ξ : H) (hξ : P ξ = ξ)
    (hInv : ∀ a ∈ A, P (a ξ) = a ξ → ∀ x : H, P x = x →
      P (a x) = a x ∧ P ((star a) x) = (star a) x) :
    {a : Op | a ∈ A ∧ P (a ξ) = a ξ} = (projectionCommutant A P : Set Op) := by
  ext a
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, mem_projectionCommutant A P hP.isSelfAdjoint]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, commute_of_preserves_fixed P a hP
      (fun x hx => (hInv a ha h x hx).1) (fun x hx => (hInv a ha h x hx).2)⟩
  · rintro ⟨ha, h⟩
    have he := congrArg (fun T : Op => T ξ) h
    change P (a ξ) = a (P ξ) at he
    exact ⟨ha, he.trans (congrArg a hξ)⟩

end Papers.LowTotalDegree.BCSHalting.WeightedFixedVonNeumann
