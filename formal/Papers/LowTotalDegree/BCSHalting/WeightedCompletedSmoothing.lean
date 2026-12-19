module

public import Papers.LowTotalDegree.BCSHalting.WeightedPowerDiagonal
public import Papers.LowTotalDegree.BCSHalting.SmoothingGapPowers
import Mathlib.Tactic

/-! The fixed Hilbert-space spectral gap gives generic weighted finite controls whenever
the bounded weighted quotient is realized in the completed Hilbert space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCompletedSmoothing

open Filter Set ContinuousLinearMap
open WeightedUniformSmoothing WeightedPowerDiagonal WeightedCutHilbert SmoothingGapPowers
open scoped Topology InnerProductSpace

variable {X : ℕ → Type} [∀ i, Fintype (X i)]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => H →L[ℂ] H

abbrev Tests (X : ℕ → Type) [∀ i, Fintype (X i)] := ∀ i, Test (X := X) i

def iterate (T : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ))
    (hT : ∀ i d (f : Test (X := X) i), ∀ x, |(T i ^ d) f.1 x| ≤ 1)
    (d : ℕ → ℕ) (f : Tests X) : Tests X :=
  fun i => ⟨(T i ^ d i) (f i).1, hT i (d i) (f i)⟩

/-- The restrictions of the completed walk and the finite norms to bounded representatives. -/
structure Realization (l : Filter ℕ) (w : ∀ i, X i → X i → ℝ) (μ : ∀ i, X i → ℝ)
    (T : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ))
    (hT : ∀ i d (f : Test (X := X) i), ∀ x, |(T i ^ d) f.1 x| ≤ 1) (L : Op) where
  lift : Tests X → H
  bound : ∀ f, ‖lift f‖ ≤ 1
  distance : ∀ f g, Tendsto (fun i => ‖measureVector (μ i) ((f i).1 - (g i).1)‖)
    l (𝓝 ‖lift f - lift g‖)
  energy : ∀ f, Tendsto (fun i => ‖energyVector (w i) (f i).1‖ ^ 2)
    l (𝓝 ((1 - L).reApplyInnerSelf (lift f)))
  power : ∀ j f, lift (iterate T hT (fun _ => j) f) = (L ^ j) (lift f)

theorem rate_to_projection [NormOneClass Op] (L P : Op) (hL : 0 ≤ L)
    (hP : IsStarProjection P) (hLP : L * P = P) (hPL : P * L = P)
    (κ : ℝ) (hκ : κ ≤ 1)
    (hGap : ∀ x, κ * ‖x - P x‖ ^ 2 ≤ (1 - L).reApplyInnerSelf x)
    (j : ℕ) (hj : 1 ≤ j) : ‖L ^ j - P‖ ≤ (1 - κ) ^ j := by
  obtain ⟨hB, hBound⟩ := off_fixed_gap L P hL hP hLP hPL κ hκ hGap
  have hN := (CStarAlgebra.norm_le_iff_le_algebraMap (L - P) (sub_nonneg.mpr hκ) hB).2 hBound
  have hBP : (L - P) * P = 0 := by rw [sub_mul, hLP, hP.isIdempotentElem, sub_self]
  have hPB : P * (L - P) = 0 := by rw [mul_sub, hPL, hP.isIdempotentElem, sub_self]
  rw [SmoothingSpectral.power_split L P (L - P) (by abel) hP.isIdempotentElem hBP hPB j hj,
    add_sub_cancel_left]
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hN _)

omit [CompleteSpace H] in
theorem energy_projection_zero (L P : Op) (hLP : L * P = P) (x : H) :
    (1 - L).reApplyInnerSelf (P x) = 0 := by
  have h : L (P x) = P x := congrArg (fun A : Op => A x) hLP
  simp [reApplyInnerSelf_apply, h]

omit [CompleteSpace H] in
theorem smoothed_lift_eq (l : Filter ℕ) [l.NeBot]
    (w : ∀ i, X i → X i → ℝ) (μ : ∀ i, X i → ℝ)
    (T : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ))
    (hT : ∀ i d (f : Test (X := X) i), ∀ x, |(T i ^ d) f.1 x| ≤ 1) (L P : Op)
    (R : Realization l w μ T hT L) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hRate : ∀ j, 1 ≤ j → ‖L ^ j - P‖ ≤ r ^ j)
    (d : ℕ → ℕ) (hd : Tendsto d l atTop)
    (hGood : ∀ i j, 1 ≤ j → j ≤ d i → ∀ f : Test (X := X) i,
      powerDistance μ T i j (d i) f ≤ r ^ j + 1 / ((d i : ℝ) + 1))
    (f : Tests X) : R.lift (iterate T hT d f) = P (R.lift f) := by
  let z := R.lift (iterate T hT d f)
  let a := R.lift f
  have hDecay : Tendsto (fun i => (1 : ℝ) / ((d i : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  have hClose (j : ℕ) (hj : 1 ≤ j) : ‖(L ^ j) a - z‖ ≤ r ^ j := by
    have hLimit : Tendsto (fun i => powerDistance μ T i j (d i) (f i)) l (𝓝 ‖(L ^ j) a - z‖) := by
      simpa only [R.power, powerDistance, iterate, a, z] using
        R.distance (iterate T hT (fun _ => j) f) (iterate T hT d f)
    have hRhs : Tendsto (fun i => r ^ j + 1 / ((d i : ℝ) + 1)) l (𝓝 (r ^ j)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := r ^ j)).add hDecay
    exact le_of_tendsto_of_tendsto hLimit hRhs ((tendsto_atTop.mp hd j).mono
      (fun i hi => hGood i j hj hi (f i)))
  have hNear (j : ℕ) (hj : 1 ≤ j) : ‖(L ^ j) a - P a‖ ≤ r ^ j := by
    have hN := (L ^ j - P).le_opNorm a
    rw [sub_apply] at hN
    exact hN.trans ((mul_le_mul (hRate j hj) (R.bound f)
      (norm_nonneg _) (pow_nonneg hr₀ _)).trans_eq (mul_one _))
  have hTotal (j : ℕ) (hj : 1 ≤ j) : ‖z - P a‖ ≤ 2 * r ^ j := calc
    _ ≤ ‖z - (L ^ j) a‖ + ‖(L ^ j) a - P a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ r ^ j + r ^ j := by
      rw [norm_sub_rev z]
      exact add_le_add (hClose j hj) (hNear j hj)
    _ = _ := by ring
  have hR : Tendsto (fun j : ℕ => 2 * r ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul 2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds hR (eventually_atTop.mpr ⟨1, hTotal⟩)))

theorem exists_controls [NormOneClass Op] (l : Filter ℕ) [l.NeBot] (hl : Tendsto id l atTop)
    (w : ∀ i, X i → X i → ℝ) (μ : ∀ i, X i → ℝ)
    (T : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ))
    (hT : ∀ i d (f : Test (X := X) i), ∀ x, |(T i ^ d) f.1 x| ≤ 1)
    (L P : Op) (R : Realization l w μ T hT L) (hL : 0 ≤ L) (hP : IsStarProjection P)
    (hLP : L * P = P) (hPL : P * L = P) (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hGap : ∀ x, κ * ‖x - P x‖ ^ 2 ≤ (1 - L).reApplyInnerSelf x)
    (hBd : ∀ i j k, BddAbove (range (powerDistance μ T i j k)))
    (hBdSlack : ∀ (d : ℕ → ℕ) i, BddAbove (range (slack w μ (fun n => T n ^ d n) κ i))) :
    ∃ (d : ℕ → ℕ) (β : ℕ → ℝ), Tendsto d l atTop ∧ Tendsto β l (𝓝 0) ∧
      (∀ i, 0 ≤ β i) ∧
      (∀ i (f : Test (X := X) i),
        ‖measureVector (μ i) (f.1 - (T i ^ d i) f.1)‖ ≤
          ‖(Real.sqrt κ)⁻¹ • energyVector (w i) f.1‖ + β i) ∧
      (∀ i (f : Test (X := X) i), ‖energyVector (w i) ((T i ^ d i) f.1)‖ ^ 2 ≤ β i ^ 2) := by
  let r : ℝ := 1 - κ
  have hr₀ : 0 ≤ r := sub_nonneg.mpr hκ₁
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hRate (j : ℕ) (hj : 1 ≤ j) : ‖L ^ j - P‖ ≤ r ^ j :=
    rate_to_projection L P hL hP hLP hPL κ hκ₁ hGap j hj
  obtain ⟨d, hd, _, hGood⟩ := exists_uniform_depth l hl μ T r hBd (by
    intro j k hj hjk f
    let b := ‖(L ^ j) (R.lift f) - (L ^ k) (R.lift f)‖
    have hOp : ‖L ^ j - L ^ k‖ ≤ r ^ j :=
      smoothing_power_difference L P hL hP hLP hPL κ hκ.le hκ₁ hGap j k hj hjk
    have hN := (L ^ j - L ^ k).le_opNorm (R.lift f)
    rw [sub_apply] at hN
    refine ⟨b, hN.trans ((mul_le_mul hOp (R.bound f)
      (norm_nonneg _) (pow_nonneg hr₀ _)).trans_eq (mul_one _)), ?_⟩
    simpa only [R.power, powerDistance, iterate, b] using
      R.distance (iterate T hT (fun _ => j) f) (iterate T hT (fun _ => k) f))
  obtain ⟨β, hβ, hβ₀, h₁, h₂⟩ := WeightedUniformSmoothing.exists_uniform_controls l w μ
    (fun i => T i ^ d i) κ (hBdSlack d) (by
      intro f
      let z := iterate T hT d f
      let a := R.lift f
      have hZ : R.lift z = P a := smoothed_lift_eq l w μ T hT L P R r hr₀ hr₁ hRate d hd hGood f
      have hpos : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
      have hD := R.distance f z
      rw [hZ] at hD
      have hEk := ((R.energy f).sqrt).const_mul (Real.sqrt κ)⁻¹
      have hEz := (R.energy z).sqrt
      rw [hZ, energy_projection_zero L P hLP a, Real.sqrt_zero] at hEz
      have hEq (q : ℝ) (hq : 0 ≤ q) : Real.sqrt (q ^ 2) = q :=
        Real.sqrt_sq hq
      simp only [hEq _ (norm_nonneg _)] at hEk hEz
      have hF : Tendsto (fun i => ‖(Real.sqrt κ)⁻¹ • energyVector (w i) (f i).1‖)
          l (𝓝 ((Real.sqrt κ)⁻¹ * Real.sqrt ((1 - L).reApplyInnerSelf a))) := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)] using hEk
      have hNorm : ‖a - P a‖ ≤ (Real.sqrt κ)⁻¹ * Real.sqrt ((1 - L).reApplyInnerSelf a) := by
        rw [inv_mul_eq_div, le_div_iff₀ hpos]
        apply Real.le_sqrt_of_sq_le
        simpa only [mul_pow, Real.sq_sqrt hκ.le, mul_comm] using hGap a
      have hh := (hD.sub hF).max hEz
      rw [max_eq_right (sub_nonpos.mpr hNorm)] at hh
      exact hh)
  exact ⟨d, β, hd, hβ, hβ₀, h₁, h₂⟩

end Papers.LowTotalDegree.BCSHalting.WeightedCompletedSmoothing
