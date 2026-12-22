module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventShortInterval
import Mathlib.Tactic

/-! Continuity and interval integrability of all three profiles in the
actual finite-dimensional resolvent calculation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventContinuity

open Matrix Set MeasureTheory ALTResolventDerivative ALTResolventPotentialDerivative
open ALTResolventDifferentialBound
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "comm" => ALTResolventAlgebra.commutator

theorem affine_continuous (lam : ℝ) (S F : Mat) : Continuous (affine lam S F) := by
  unfold affine
  fun_prop

theorem resolvent_continuousOn_nonneg (lam : ℝ) (hL : 0 < lam) (S F : Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (resolvent lam S F) (Icc a b) := by
  intro t ht
  exact (resolvent_hasDerivAt_nonneg lam hL S F hS hF t (ha.trans ht.1)).continuousAt
    |>.continuousWithinAt

theorem continuous_trace : Continuous (Matrix.trace : Mat → ℂ) := by
  unfold Matrix.trace Matrix.diag
  fun_prop

theorem potential_continuousOn (lam : ℝ) (hL : 0 < lam) (S F u : Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) :
    ContinuousOn (potential lam S F u) (Icc 0 1) := by
  have hd := resolvent_continuousOn_nonneg lam hL S F hS hF 0 1 le_rfl
  have ha : ContinuousOn (affine lam S F) (Icc 0 1) := (affine_continuous lam S F).continuousOn
  have hu : ContinuousOn (fun _ : ℝ => u) (Icc 0 1) := continuousOn_const
  have hM := ((ha.mul hu).mul hd).mul hu
  exact ((Complex.continuous_re.comp continuous_trace).comp_continuousOn hM).sub continuousOn_const

theorem drift_intervalIntegrable (lam : ℝ) (hL : 0 < lam) (S F u : Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) :
    IntervalIntegrable (potentialDrift lam S F u) volume 0 1 := by
  have hd := resolvent_continuousOn_nonneg lam hL S F hS hF 0 1 le_rfl
  have ha : ContinuousOn (affine lam S F) (Icc 0 1) := (affine_continuous lam S F).continuousOn
  have hu : ContinuousOn (fun _ : ℝ => u) (Icc 0 1) := continuousOn_const
  have hF' : ContinuousOn (fun _ : ℝ => F) (Icc 0 1) := continuousOn_const
  have hLeft := ((hF'.mul hu).mul hd).mul hu
  have hB := (hu.mul ha).mul hu
  have hRight := ((hF'.mul hd).mul hB).mul hd
  let τ (X : Mat) := (Matrix.trace X).re
  have hτ : Continuous τ := Complex.continuous_re.comp continuous_trace
  exact ((hτ.comp_continuousOn hLeft).sub (hτ.comp_continuousOn hRight)).intervalIntegrable_of_Icc
    zero_le_one

theorem zNorm_intervalIntegrable_sq (lam : ℝ) (hL : 0 < lam) (S F u : Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => zNorm lam S F u t ^ 2) volume a b := by
  have hd := resolvent_continuousOn_nonneg lam hL S F hS hF a b ha
  have hu : ContinuousOn (fun _ : ℝ => u) (Icc a b) := continuousOn_const
  have hF' : ContinuousOn (fun _ : ℝ => F) (Icc a b) := continuousOn_const
  have hc := ((hu.mul hd).sub (hd.mul hu)).mul hF'
  exact (hc.norm.pow 2).intervalIntegrable_of_Icc hab

end Papers.LowTotalDegree.BCSHalting.ALTResolventContinuity
