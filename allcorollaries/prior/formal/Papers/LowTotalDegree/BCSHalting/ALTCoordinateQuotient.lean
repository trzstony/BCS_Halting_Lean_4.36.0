module

public import Papers.LowTotalDegree.BCSHalting.ALTAllCoordinates
import Mathlib.Tactic

/-! The nearby doubled coordinate tuple represents the exact original
unitary tuple in the tracial quotient, with no lower dimension bound
beyond the given large set. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCoordinateQuotient

open Matrix Filter TracialMatrixQuotient TracialHilbertAction
open ALTTracialTransition ALTTracialEnergy ALTActualGapSmoothing
open ALTFiniteExpandingPartition ALTAllCoordinates
open scoped Topology Matrix.Norms.Frobenius

variable {k : Type} [Fintype k] [Nonempty k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

omit [Nonempty k] in
theorem coordinate_unitary_class (U : k → Units dim) (gap : ℝ) (β : ℕ → ℝ)
    (hβ : Tendsto β Ω (𝓝 0))
    (D : ∀ i, ExpandingPartition (fun j => U j i) gap (β i))
    (j : k × Bool) :
    q dim Ω (unitaryMatrix dim (U j.1)) =
      q dim Ω (unitaryMatrix dim (fun i => (D i).units j)) := by
  apply (q_eq_iff dim Ω _ _).mpr
  let R (i : ℕ) : ℝ := norm₂ dim i ((U j.1 i : M dim i) - ((D i).units j : M dim i))
  have hR (i : ℕ) : 0 ≤ R i := norm₂_nonneg _ _ _
  have hBound (i : ℕ) : R i ^ 2 ≤ β i := by
    unfold R norm₂
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (dim i : ℝ))]
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (k × Bool))) (a := j)
      (f := fun j => ‖(U j.1 i : M dim i) - ((D i).units j : M dim i)‖ ^ 2 /
        Fintype.card (Fin (dim i))) (fun _ _ => by positivity) (Finset.mem_univ j)
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using h.trans (D i).near
  have hNonneg (i : ℕ) := (sq_nonneg (R i)).trans (hBound i)
  have hUpper (i : ℕ) : R i ≤ √(β i) := by
    exact (sq_le_sq₀ (hR i) (Real.sqrt_nonneg _)).mp
      ((hBound i).trans_eq (Real.sq_sqrt (hNonneg i)).symm)
  have hLim : Tendsto (fun i => √(β i)) Ω (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hβ
    simpa only [Function.comp_def, Real.sqrt_zero] using hh
  change Tendsto R Ω (𝓝 0)
  exact tendsto_const_nhds.squeeze hLim hR hUpper

theorem actual_coordinate_lifts (U : k → Units dim)
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hdim : ∀ᶠ i in (↑Ω : Filter ℕ), 0 < dim i)
    (hg : ∀ x ∈ (HilbertFixedProjection.fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x) :
    ∃ β : ℕ → ℝ, ∃ D : ∀ i, ExpandingPartition (fun j => U j i) (κ ^ 2 / 2 ^ (28 : ℕ)) (β i),
      Tendsto β Ω (𝓝 0) ∧ ∀ j : k × Bool,
        q dim Ω (unitaryMatrix dim (U j.1)) =
          q dim Ω (unitaryMatrix dim (fun i => (D i).units j)) := by
  obtain ⟨β, hβ, hD⟩ := actual_all_coordinates dim Ω U κ hκ hκ' hΩ hdim hg
  let D (i : ℕ) := Classical.choice (hD i)
  exact ⟨β, D, hβ, coordinate_unitary_class dim Ω U _ β hβ D⟩

end Papers.LowTotalDegree.BCSHalting.ALTCoordinateQuotient
