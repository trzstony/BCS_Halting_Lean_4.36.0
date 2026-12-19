module

public import Papers.LowTotalDegree.BCSHalting.ALTSpectralRankTrace
public import Papers.LowTotalDegree.BCSHalting.ALTResolventBoundarySymmetry
public import Papers.LowTotalDegree.BCSHalting.ALTResolventOverlap
import Mathlib.Tactic

/-! Resolvent-family coverage and its final low-spectrum cost. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventCoverage

open Matrix ALTTraceCoverage ALTSpectralRankTrace ALTHermitianCoarea
open ALTPositiveResolventSteps ALTResolventBoundarySymmetry BaseSchmidtMismatch
open scoped MatrixOrder ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "rslv" => ALTPositiveResolventSteps.resolvent

def sequenceIncrement (lam : ℝ) (F : ℕ → Mat) (i : ℕ) : Mat :=
  increment lam (prefixSum F i) (F i)

theorem sequenceIncrement_bounds (lam : ℝ) (hL : 0 < lam) (F : ℕ → Mat)
    (hF : ∀ i, (F i).PosSemidef) (i : ℕ) :
    0 ≤ sequenceIncrement lam F i ∧ sequenceIncrement lam F i ≤ 1 :=
  increment_bounds lam hL _ _ (prefixSum_pos F hF i) (hF i)

theorem sum_increments (lam : ℝ) (hL : 0 < lam) (F : ℕ → Mat) (m : ℕ) :
    (∑ i ∈ Finset.range m, sequenceIncrement lam F i) =
      1 - lam • rslv lam (prefixSum F m) := by
  unfold sequenceIncrement increment
  have hStep (i : ℕ) : prefixSum F i + F i = prefixSum F (i + 1) :=
    (Finset.sum_range_succ F i).symm
  simp_rw [hStep]
  rw [← Finset.smul_sum, ALTResolventDifference.telescope, smul_sub, prefixSum,
    Finset.range_zero, Finset.sum_empty, resolvent_zero _ hL, smul_smul,
    mul_inv_cancel₀ hL.ne', one_smul]

theorem sum_increments_le_one (lam : ℝ) (hL : 0 < lam) (F : ℕ → Mat)
    (hF : ∀ i, (F i).PosSemidef) (m : ℕ) :
    (∑ i ∈ Finset.range m, sequenceIncrement lam F i) ≤ 1 := by
  rw [sum_increments lam hL]
  exact sub_le_self _ (smul_nonneg hL.le (resolvent_nonneg lam hL _ (prefixSum_pos F hF m)))

theorem sum_shifted_increments (lam : ℝ) (hL : 0 < lam) (F : ℕ → Mat) (m : ℕ) :
    (∑ i : Fin m, sequenceIncrement lam F (i.val + 1)) =
      1 - lam • rslv lam (prefixSum F (m + 1)) - sequenceIncrement lam F 0 := by
  have h := sum_increments lam hL F (m + 1)
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at h
  change sequenceIncrement lam F 0 +
    (∑ i : Fin m, sequenceIncrement lam F (i.val + 1)) = _ at h
  rw [← h]
  abel

theorem resolvent_spectral (lam : ℝ) (hL : 0 < lam) (S : Mat) (hS : S.PosSemidef) :
    lam • rslv lam S = basis hS.isHermitian.eigenvectorUnitary
      (weight (fun i => lam / (lam + hS.isHermitian.eigenvalues i))) := by
  let U := hS.isHermitian.eigenvectorUnitary
  let v := hS.isHermitian.eigenvalues
  let W := basis U (weight (fun i => lam / (lam + v i)))
  have hw : weight (fun _ : n => lam) = lam • (1 : Mat) := by
    rw [← weight_one (n := n), weight_smul]
    simp only [mul_one]
  have hm : basis U (lam • (1 : Mat)) = lam • (1 : Mat) := by
    change (U : Mat) * (lam • (1 : Mat)) * (U : Mat)ᴴ = _
    have hU : (U : Mat) * (U : Mat)ᴴ = 1 := Unitary.coe_mul_star_self U
    rw [mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hU]
  have hd : shift lam S = basis U (weight (fun i => lam + v i)) := by
    have hs : S = basis U (weight v) := hS.isHermitian.spectral_theorem
    rw [← weight_add (fun _ => lam) v, map_add, hw, hm, shift, hs]
  have h : W * shift lam S = lam • (1 : Mat) := by
    unfold W
    rw [hd, ← map_mul, weight_mul]
    have hEq (i : n) : (lam / (lam + v i)) * (lam + v i) = lam :=
      div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg hL (hS.eigenvalues_nonneg i)).ne'
    simp only [hEq]
    rw [hw, hm]
  have h' := congrArg (fun A : Mat => A * rslv lam S) h
  rw [Matrix.mul_assoc, mul_resolvent lam hL S hS, Matrix.mul_one,
    smul_mul_assoc, Matrix.one_mul] at h'
  exact h'.symm

def lowCount (S : Mat) (hS : S.PosSemidef) (γ : ℝ) : ℝ :=
  ∑ i, if hS.isHermitian.eigenvalues i ≤ γ then 1 else 0

theorem resolvent_low_trace (γ : ℝ) (hγ : 0 < γ) (S : Mat) (hS : S.PosSemidef) :
    traceR ((γ ^ 2) • rslv (γ ^ 2) S) ≤ lowCount S hS γ + γ * Fintype.card n := by
  rw [resolvent_spectral _ (by positivity) S hS, traceR_basis, traceR_weight]
  unfold lowCount
  have hc : γ * (Fintype.card n : ℝ) = (∑ _i : n, γ) := by simp [mul_comm]
  rw [hc, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let x := hS.isHermitian.eigenvalues i
  have hx : 0 ≤ x := hS.eigenvalues_nonneg i
  have hden : 0 < γ ^ 2 + x := add_pos_of_pos_of_nonneg (by positivity) hx
  change γ ^ 2 / (γ ^ 2 + x) ≤ (if x ≤ γ then 1 else 0) + γ
  by_cases hi : x ≤ γ
  · rw [ite_eq_left hi]
    exact ((div_le_one hden).mpr (le_add_of_nonneg_right hx)).trans (le_add_of_nonneg_right hγ.le)
  · rw [ite_eq_right hi, zero_add, div_le_iff₀ hden]
    have hh : 0 ≤ γ * (x - γ) := mul_nonneg hγ.le (sub_nonneg.mpr (le_of_not_ge hi))
    nlinarith [mul_nonneg hγ.le (sq_nonneg γ)]

theorem coverage_deficit (lam : ℝ) (hL : 0 < lam) (s : ℝ) (hs : 0 ≤ s)
    (F : ℕ → Mat) (hF : ∀ i, (F i).PosSemidef) (m : ℕ) :
    let D (i : ℕ) := sequenceIncrement lam F i
    let hD (i : ℕ) := Matrix.nonneg_iff_posSemidef.mp (sequenceIncrement_bounds lam hL F hF i).1
    let Q (i : Fin m) := spectralCut (hD (i.val + 1)).isHermitian s
    let hQ : (∑ i, Q i).PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
      ALTProjectionThreshold.projection_pos (Q i)
        (spectralCut_isProj _ _).1 (spectralCut_isProj _ _).2
    deficit hQ ≤
      traceR (D 0) + traceR (lam • rslv lam (prefixSum F (m + 1))) +
        s * ∑ i : Fin m, ((D (i.val + 1)).rank : ℝ) := by
  intro D hD Q hQ
  let Z (i : Fin m) := cutLoss (hD (i.val + 1)).isHermitian s
  let R := lam • rslv lam (prefixSum F (m + 1))
  have hZ (i : Fin m) : (Z i).PosSemidef := cutLoss_pos _ _ hs
  have hR : R.PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg lam hL _ (prefixSum_pos F hF _))).smul hL.le
  have hMaj (i : Fin m) : D (i.val + 1) ≤ Q i + Z i :=
    le_cut_add_loss _ _ (sequenceIncrement_bounds lam hL F hF _).2 s hs
  have hM : (∑ i : Fin m, D (i.val + 1)) ≤ (∑ i, Q i) + ∑ i, Z i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hMaj i)
  have hMt : 1 - (∑ i, Q i) ≤ D 0 + R + ∑ i, Z i := by
    have he : (∑ i : Fin m, D (i.val + 1)) = 1 - R - D 0 := sum_shifted_increments lam hL F m
    rw [he] at hM
    apply Matrix.le_iff.mpr
    have hh := Matrix.le_iff.mp hM
    convert hh using 1
    abel
  apply (deficit_le_majorant _ _ hQ
    (((hD 0).add hR).add (Matrix.posSemidef_sum _ fun i _ => hZ i)) hMt).trans_eq
  simp only [traceR, Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum]
  change _ + _ + (∑ i : Fin m, traceR (Z i)) = _
  simp only [Z, cutLoss_trace, Finset.mul_sum]
  rfl

end Papers.LowTotalDegree.BCSHalting.ALTResolventCoverage
