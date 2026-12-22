module

public import Papers.LowTotalDegree.BCSHalting.ALTCoordinateQuotient
public import Papers.LowTotalDegree.BCSHalting.ALTScalarPinchEstimate
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
import Mathlib.Tactic

/-! Asymptotic scalar pinching for matrices in the actual relative
commutant. It is a metric approximation statement, independent of how
the bounded scalar-center representatives are ultimately assembled. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTracialScalarApprox

open Matrix Filter TracialMatrixQuotient TracialActionGeometry
open ALTTracialTransition ALTTracialEnergy ALTMatrixSmoothing ALTNormalizedCoarea
open ALTFiniteExpandingPartition ALTScalarPinchEstimate ALTCoordinateQuotient
open scoped Topology Matrix.Norms.Frobenius

variable {S : Type} [Fintype S]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem commuting_energy_zero (V : S → Units dim) (X : BSeq dim)
    (hV : ∀ j, Commute (q dim Ω (unitaryMatrix dim (V j))) (q dim Ω X)) :
    Tendsto (fun i => normalizedEnergy (fun j => V j i) (X.val i)) Ω (𝓝 0) := by
  have hvan (j : S) :
      Tendsto (fun i => norm₂ dim i ((V j i : M dim i) * X.val i - X.val i * (V j i))) Ω
        (𝓝 0) :=
    (commute_iff_vanishing dim Ω (unitaryMatrix dim (V j)) X).mp (hV j)
  have hC (j : S) (i : ℕ) : norm₂ dim i (conjMap (V j i) (X.val i) - X.val i) =
      norm₂ dim i ((V j i : M dim i) * X.val i - X.val i * (V j i)) := by
    unfold norm₂
    rw [comm_norm_eq_conj]
  simp_rw [normalized_energy_formula dim V, hC]
  have hSum : Tendsto
      (fun i => ∑ j, norm₂ dim i ((V j i : M dim i) * X.val i - X.val i * (V j i)) ^ 2) Ω
        (𝓝 (∑ _ : S, (0 : ℝ) ^ 2)) :=
    tendsto_finsetSum _ fun j _ => (hvan j).pow 2
  simpa only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_div] using
    hSum.div_const (4 * (Fintype.card S : ℝ))

omit [Fintype S] in
theorem scalar_approximation_of_finite_lifts {k : Type} [Fintype k] [Nonempty k]
    (U : k → Units dim) (gap : ℝ) (hGap : 0 < gap) (β : ℕ → ℝ)
    (D : ∀ i, ExpandingPartition (fun j => U j i) gap (β i))
    (hβ : Tendsto β Ω (𝓝 0)) (X : BSeq dim)
    (hX : ∀ j, Commute (q dim Ω (unitaryMatrix dim (U j))) (q dim Ω X)) :
    Tendsto (fun i => norm₂ dim i
      (pinch (D i).block (X.val i) - scalarPinch (D i).block (X.val i))) Ω (𝓝 0) := by
  let V (j : k × Bool) : Units dim := fun i => (D i).units j
  have hVC (j : k × Bool) : Commute (q dim Ω (unitaryMatrix dim (V j))) (q dim Ω X) := by
    rw [← coordinate_unitary_class dim Ω U gap β hβ D j]
    exact hX j.1
  have hE := commuting_energy_zero dim Ω V X hVC
  let E (i : ℕ) := normalizedEnergy (D i).units (X.val i)
  have hEs : Tendsto (fun i => √(E i / gap)) Ω (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hE.div_const gap)
    simpa only [Function.comp_def, zero_div, Real.sqrt_zero] using hh
  let R (i : ℕ) := norm₂ dim i
    (pinch (D i).block (X.val i) - scalarPinch (D i).block (X.val i))
  have hR (i : ℕ) : 0 ≤ R i := norm₂_nonneg _ _ _
  have hBound (i : ℕ) : R i ^ 2 ≤ E i / gap := by
    by_cases hi : dim i = 0
    · have hEne : 0 ≤ E i := by
        unfold E normalizedEnergy ALTNormalizedCoarea.denom ALTMatrixCoarea.energy
        positivity
      simpa only [R, norm₂, hi, Nat.cast_zero, Real.sqrt_zero, div_zero,
        zero_pow (by norm_num : 2 ≠ 0)] using (div_nonneg hEne hGap.le)
    · let _ : Nonempty (Fin (dim i)) := ⟨⟨0, Nat.pos_of_ne_zero hi⟩⟩
      have e := finite_scalar_pinch (fun j => U j i) gap (β i) (D i) (X.val i)
      unfold R norm₂
      rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (dim i : ℝ))]
      apply (le_div_iff₀ hGap).mpr
      simpa only [Fintype.card_fin, mul_comm gap] using e
  have hUpper (i : ℕ) : R i ≤ √(E i / gap) := by
    have h : 0 ≤ E i / gap := (sq_nonneg _).trans (hBound i)
    exact (sq_le_sq₀ (hR i) (Real.sqrt_nonneg _)).mp
      ((hBound i).trans_eq (Real.sq_sqrt h).symm)
  change Tendsto R Ω (𝓝 0)
  exact tendsto_const_nhds.squeeze hEs hR hUpper

end Papers.LowTotalDegree.BCSHalting.ALTTracialScalarApprox
