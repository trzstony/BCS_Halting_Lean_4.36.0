module

public import Papers.LowTotalDegree.BCSHalting.CVYFullPolarScore
public import Papers.LowTotalDegree.BCSHalting.CVYFullWordWalk
public import Papers.LowTotalDegree.BCSHalting.CVYFullRelatorAveraging
public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAmbientSlice
import Mathlib.Tactic

/-! Retained CVY score: transfer the bounded-length estimate from the
literal polar unitary family in rank coordinates to the ambient cut. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullRetainedScore

open Matrix Finset Round CornerWordTransport ALTActualStack ALTCornerGapFrame
open CVYFullWordWalk CVYFullCornerWord CVYFullCornerPolar CVYFullRelatorAveraging
open CVYFullPolarScore CVYFullHermitianDefects CVYFullSpectralAmbientSlice
open scoped Matrix.Norms.Frobenius

variable {n S R F : Type} [Fintype n] [DecidableEq n] [Fintype S] [DecidableEq S] [Fintype R]
local notation "M" => Matrix n n ℂ
local notation "C" r => Matrix (Fin r) (Fin r) ℂ
local notation "m" => (Fintype.card S : ℝ)
local notation "D" => (Fintype.card n : ℝ)

variable [Ring F] [CharP F 2]

/-- This is the bounded-length input without the shared dimension denominator.
In dimension zero both sides are zero; it follows from the positive-rank
normalized bounded-length estimate. -/
def BaseBound (gen : S → F) (words : R → Word S) (ν : R → ℝ) (C₁ : ℝ) : Prop :=
  ∀ (r : ℕ) (B : S → unitary (C r)), ∃ π : Multiplicative F →* unitary (C r),
    (∑ s, ‖(B s : C r) - (π (Multiplicative.ofAdd (gen s)) : C r)‖ ^ 2) / m ≤
      C₁ * ∑ t, ν t * ‖(eval (A := unitary (C r)) B (words t) : C r) - 1‖ ^ 2

omit [DecidableEq S] [CharP F 2] in
theorem baseBound_of_normalized (gen : S → F) (words : R → Word S) (ν : R → ℝ) (C₁ : ℝ)
    (h : ∀ (r : ℕ), 0 < r → ∀ (B : S → unitary (C r)),
      ∃ π : Multiplicative F →* unitary (C r),
        (∑ s, normSq ((B s : C r) - (π (Multiplicative.ofAdd (gen s)) : C r))) / m ≤
          C₁ * ∑ t, ν t * normSq ((eval (A := unitary (C r)) B (words t) : C r) - 1)) :
    BaseBound gen words ν C₁ := by
  intro r B
  by_cases hr : 0 < r
  · obtain ⟨π, hp⟩ := h r hr B
    refine ⟨π, ?_⟩
    simp only [normSq, Fintype.card_fin, ← mul_div_assoc, ← Finset.sum_div] at hp
    rw [div_right_comm] at hp
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hr)).mp hp
  · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
    subst r
    let π : Multiplicative F →* unitary (C 0) := 1
    refine ⟨π, ?_⟩
    have hm (X : C 0) : X = 0 := Subsingleton.elim _ _
    simp only [hm, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div, mul_zero, le_refl]

omit [Fintype S] [DecidableEq S] [DecidableEq n] in
private theorem lift_signed {r : ℕ} (P : M) (hP : P.IsHermitian)
    (J : Matrix n (Fin r) ℂ) (hJ : Jᴴ * J = 1) (hE : J * Jᴴ = P)
    (B : S → CornerUnitary P) (a : Letter S) :
    lift J (signed (A := unitary (C r)) (fun s => cornerCoordinates J hJ hE (B s)) a : C r) =
      (signedCorner hP B a).val := by
  rcases a with ⟨s, bit⟩
  cases bit
  · exact lift_cornerCoordinates J P hJ hE (B s)
  · change lift J (cornerCoordinates J hJ hE (B s) : C r)ᴴ = (B s).valᴴ
    rw [← lift_adjoint, lift_cornerCoordinates J P hJ hE]

omit [Fintype S] [DecidableEq S] [DecidableEq n] in
theorem lift_evaluated_word {r : ℕ} (P : M) (hP : IsProj P)
    (J : Matrix n (Fin r) ℂ) (hJ : Jᴴ * J = 1) (hE : J * Jᴴ = P)
    (B : S → CornerUnitary P) (w : Word S) :
    lift J (eval (A := unitary (C r)) (fun s => cornerCoordinates J hJ hE (B s)) w : C r) =
      (word hP.1 hP.2 (signedCorner hP.1 B) w).val := by
  induction w with
  | nil => simp only [eval_empty, Submonoid.coe_one, word, List.foldr_nil, identity, lift,
      Matrix.mul_one, hE]
  | cons a w ih =>
    let U := fun s => cornerCoordinates J hJ hE (B s)
    change lift J ((signed (A := unitary (C r)) U a : C r) *
      (eval (A := unitary (C r)) U w : C r)) =
      (signedCorner hP.1 B a).val * (word hP.1 hP.2 (signedCorner hP.1 B) w).val
    rw [lift_mul J hJ, lift_signed P hP.1 J hJ hE B, ih]

theorem polar_relator_bound (U : S → unitary M) (P : M) (hP : IsProj P)
    (B : S → CornerUnitary P) (hB : ∀ a : Letter S,
      ‖(signedUnitary U a : M) * P - (signedCorner hP.1 B a).val‖ ^ 2 ≤
        2 * ‖(1 - P) * (U a.1 : M) * P‖ ^ 2)
    (words : R → Word S) (μ : S → ℝ) (ν : R → ℝ) (hν : ∀ r, 0 ≤ ν r)
    (L : ℕ) (hL : ∀ r, (words r).length ≤ L)
    (hDom : ∀ s, (∑ r, ν r * (occurrences s (words r) : ℝ)) ≤ 2 * (L : ℝ) * μ s) :
    (∑ r, ν r * ‖(word hP.1 hP.2 (signedCorner hP.1 B) (words r)).val - P‖ ^ 2) ≤
      2 * (∑ r, ν r * ‖((eval (A := unitary M) U (words r) : M) - 1) * P‖ ^ 2) +
        8 * (L : ℝ) ^ 2 * ∑ s, μ s * ‖(1 - P) * (U s : M) * P‖ ^ 2 := by
  let ell (s : S) := ‖(1 - P) * (U s : M) * P‖ ^ 2
  let z (r : R) := ‖((eval (A := unitary M) U (words r) : M) - 1) * P‖ ^ 2
  let e (r : R) := ((words r).map fun a => ell a.1).sum
  have hW (r : R) : ‖(word hP.1 hP.2 (signedCorner hP.1 B) (words r)).val - P‖ ^ 2 ≤
      2 * z r + 4 * (L : ℝ) * e r :=
    relator_error_le hP.1 hP.2 (signedUnitary U) (signedCorner hP.1 B) (fun a => ell a.1)
      hB (words r) L (hL r)
  have hA := occurrence_average_le words μ ν L ell (fun _ => sq_nonneg _) hDom
  calc
    _ ≤ ∑ r, ν r * (2 * z r + 4 * (L : ℝ) * e r) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hW r) (hν r)
    _ = 2 * (∑ r, ν r * z r) + (4 * (L : ℝ)) * ∑ r, ν r * e r := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun r _ => by ring
    _ ≤ 2 * (∑ r, ν r * z r) + (4 * (L : ℝ)) * (2 * (L : ℝ) * ∑ s, μ s * ell s) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (by positivity))
    _ = _ := by
      change 2 * (∑ r, ν r * z r) + (4 * (L : ℝ)) * (2 * (L : ℝ) * ∑ s, μ s * ell s) =
        2 * (∑ r, ν r * z r) + 8 * (L : ℝ) ^ 2 * ∑ s, μ s * ell s
      ring

set_option maxHeartbeats 1100000 in
-- Transfer every signed relator through the frame and then normalize one score inequality.
theorem retained_score [Nonempty S] (gen : S → F) (U : S → unitary M) (P : M) (hP : IsProj P)
    (words : R → Word S) (μ : S → ℝ) (ν : R → ℝ) (hν : ∀ r, 0 ≤ ν r)
    (L : ℕ) (hL : ∀ r, (words r).length ≤ L) (hUnif : ∀ s, 1 / m ≤ 2 * μ s)
    (hDom : ∀ s, (∑ r, ν r * (occurrences s (words r) : ℝ)) ≤ 2 * (L : ℝ) * μ s)
    (C₁ : ℝ) (hC : 0 ≤ C₁) (hBase : BaseBound gen words ν C₁) :
    let ell := ∑ s, μ s * normSq ((1 - P) * (U s : M) * P)
    let z := ∑ r, ν r * normSq (((eval (A := unitary M) U (words r) : M) - 1) * P)
    ∃ J : Matrix n (Fin P.rank) ℂ, ∃ π : Multiplicative F →* unitary (C P.rank),
      Jᴴ * J = 1 ∧ J * Jᴴ = P ∧
      tau P - (4 * ell + C₁ * (2 * z + 8 * (L : ℝ) ^ 2 * ell)) ≤
        (∑ s, tau (hermPart (U s) * lift J (π (Multiplicative.ofAdd (gen s))))) / m := by
  dsimp only
  obtain ⟨J, hJ, hE⟩ := exists_rank_frame P hP
  obtain ⟨B, hB⟩ := exists_signed_polars U P hP.1 hP.2
  let Bc s := cornerCoordinates J hJ hE (B s)
  obtain ⟨π, hb⟩ := hBase P.rank Bc
  refine ⟨J, π, hJ, hE, ?_⟩
  let ell s := ‖(1 - P) * (U s : M) * P‖ ^ 2
  let l := ∑ s, μ s * ell s
  let z := ∑ r, ν r * ‖((eval (A := unitary M) U (words r) : M) - 1) * P‖ ^ 2
  let Yc (s : S) := (π (Multiplicative.ofAdd (gen s)) : C P.rank)
  let Y (s : S) := lift J (Yc s)
  have hOne : lift J (1 : C P.rank) = P := by simp only [lift, Matrix.mul_one, hE]
  have hEval (r : R) :
      ‖(eval (A := unitary (C P.rank)) Bc (words r) : C P.rank) - 1‖ ^ 2 =
        ‖(word hP.1 hP.2 (signedCorner hP.1 B) (words r)).val - P‖ ^ 2 := by
    rw [← lift_norm_sq J hJ, lift_sub, lift_evaluated_word P hP J hJ hE B, hOne]
  have hGenNorm (s : S) : ‖(Bc s : C P.rank) - Yc s‖ ^ 2 = ‖(B s).val - Y s‖ ^ 2 := by
    rw [← lift_norm_sq J hJ, lift_sub, show lift J (Bc s : C P.rank) = (B s).val from
      lift_cornerCoordinates J P hJ hE (B s)]
  change (∑ s, ‖(Bc s : C P.rank) - Yc s‖ ^ 2) / m ≤
    C₁ * ∑ r, ν r * ‖(eval (A := unitary (C P.rank)) Bc (words r) : C P.rank) - 1‖ ^ 2 at hb
  simp only [hEval, hGenNorm] at hb
  have hRel := polar_relator_bound U P hP B hB words μ ν hν L hL hDom
  have hDist : (∑ s, ‖(B s).val - Y s‖ ^ 2) / m ≤ C₁ * (2 * z + 8 * (L : ℝ)^2 * l) :=
    hb.trans (mul_le_mul_of_nonneg_left hRel hC)
  have hEeach (s : S) : P.trace.re - (hermPart (U s) * Y s).trace.re ≤
      2 * ell s + ‖(B s).val - Y s‖ ^ 2 := by
    have hY := representation_reflection π (gen s)
    have hHerm : (Y s).IsHermitian := by
      change (lift J (Yc s))ᴴ = _
      rw [lift_adjoint, hY.1.eq]
    have hSq : Y s * Y s = P := by
      change lift J (Yc s) * lift J (Yc s) = P
      rw [← lift_mul J hJ, hY.2, hOne]
    have hLeft : P * Y s = Y s := by
      change P * lift J (Yc s) = _
      calc
        P * lift J (Yc s) = lift J (1 : C P.rank) * lift J (Yc s) :=
          congrArg (fun Z : M => Z * lift J (Yc s)) hOne.symm
        _ = Y s := by rw [← lift_mul J hJ, Matrix.one_mul]
    exact score_leakage_gap (U s) P (Y s) hP hHerm hSq hLeft (B s) (hB (s, false))
  have hSum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset S)) => hEeach s
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hSum
  have hm : 0 < m := by positivity
  have hMean := div_le_div_of_nonneg_right hSum hm.le
  rw [sub_div, mul_div_cancel_left₀ _ hm.ne', add_div, mul_div_assoc] at hMean
  have hLeak : (∑ s, ell s) / m ≤ 2 * l := by
    rw [Finset.sum_div, show l = ∑ s, μ s * ell s from rfl, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    rw [div_eq_mul_inv, mul_comm (ell s), ← one_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hUnif s) (by exact sq_nonneg _)
  have hRaw : P.trace.re - (4 * l + C₁ * (2 * z + 8 * (L : ℝ)^2 * l)) ≤
      (∑ s, (hermPart (U s) * Y s).trace.re) / m := by linarith only [hMean, hLeak, hDist]
  have hf := div_le_div_of_nonneg_right hRaw (by positivity : 0 ≤ D)
  simpa only [normSq, tau, ← mul_div_assoc, ← Finset.sum_div, ← add_div, ← sub_div,
    div_right_comm _ D m, Y, Yc, z, l, ell] using hf

end Papers.LowTotalDegree.BCSHalting.CVYFullRetainedScore
