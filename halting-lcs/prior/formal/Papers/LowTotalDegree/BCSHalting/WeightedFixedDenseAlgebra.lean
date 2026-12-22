module

public import Papers.LowTotalDegree.BCSHalting.WeightedFixedVonNeumann
import Mathlib.Tactic

/-! Derive the fixed-algebra von Neumann conclusion from algebraic
closure on bounded elements and density in the completed fixed vectors. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedFixedVonNeumann

open ContinuousLinearMap Set

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

def cyclicSet (D : StarSubalgebra ℂ Op) (ξ : H) : Set H :=
  (fun a : Op => a ξ) '' (D : Set Op)

theorem fixed_multiplier_preserves_closure (D : StarSubalgebra ℂ Op) (P : Op)
    (ξ : H) (hD : ∀ a ∈ D, P (a ξ) = a ξ) {a : Op} (ha : a ∈ D)
    {x : H} (hx : x ∈ closure (cyclicSet D ξ)) : P (a x) = a x := by
  let S := {x : H | P (a x) = a x}
  have hClosed : IsClosed S := isClosed_eq (P.continuous.comp a.continuous) a.continuous
  apply (closure_minimal _ hClosed) hx
  rintro _ ⟨b, hb, rfl⟩
  exact hD (a * b) (mul_mem ha hb)

/-- A star algebra of fixed bounded elements is von Neumann in its
ambient concrete tracial representation once its cyclic vectors are
dense in the Hilbert-space fixed vectors. Multipliers preserve that
space by continuity, which is the nontrivial closure mechanism. -/
theorem fixed_set_eq_projectionCommutant_of_dense
    (A : VonNeumannAlgebra H) (D : StarSubalgebra ℂ Op) (P : Op)
    (hP : IsStarProjection P) (ξ : H) (hξ : P ξ = ξ)
    (hD : ∀ a : Op, a ∈ D ↔ a ∈ A ∧ P (a ξ) = a ξ)
    (hDense : ∀ x : H, P x = x → x ∈ closure (cyclicSet D ξ)) :
    (D : Set Op) = (projectionCommutant A P : Set Op) := by
  have hD' : ∀ a ∈ D, P (a ξ) = a ξ := fun a ha => ((hD a).mp ha).2
  have hset : (D : Set Op) = {a : Op | a ∈ A ∧ P (a ξ) = a ξ} :=
    Set.ext hD
  rw [hset]
  apply fixed_set_eq_projectionCommutant A P hP ξ hξ
  intro a ha hFixed x hx
  have haD := (hD a).mpr ⟨ha, hFixed⟩
  exact ⟨fixed_multiplier_preserves_closure D P ξ hD' haD (hDense x hx),
    fixed_multiplier_preserves_closure D P ξ hD' (star_mem haD) (hDense x hx)⟩

end Papers.LowTotalDegree.BCSHalting.WeightedFixedVonNeumann
