module

public import Papers.LowTotalDegree.BCSHalting.CVYFullComplementScore
public import Papers.LowTotalDegree.BCSHalting.CVYFullHermitianDefects
public import Papers.LowTotalDegree.BCSHalting.ALTCornerGapFrame
import Mathlib.Tactic

/-! The complementary character score on the actual projection corner.
The frame is an exact isometry; all trace and leakage terms are measured
on the original ambient matrix space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullPhysicalComplement

open Matrix Round Finset BaseSchmidtMismatch ALTTraceCoverage
open ALTSpectralRankTrace ALTProjectionThreshold ALTCornerGapFrame PolarCornerError
open CVYFullComplementScore CVYFullHermitianDefects
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {n F S : Type} [Fintype n] [DecidableEq n] [Field F] [Algebra (ZMod 2) F]
variable [Finite F] [CharP F 2] [Fintype S] [Nonempty S]
local notation "M" => Matrix n n ℂ

theorem cross_gram (Q H : M) (hQ : IsProj Q) (hH : H.IsHermitian) :
    (((1 - Q) * H * Q)ᴴ * ((1 - Q) * H * Q)) = Q * H * (1 - Q) * H * Q := by
  let P := 1 - Q
  obtain ⟨hP, hPP⟩ := complement_projection Q hQ.1 hQ.2
  change (P * H * Q)ᴴ * (P * H * Q) = Q * H * P * H * Q
  have hPH : Pᴴ = P := hP
  simp only [Matrix.conjTranspose_mul, hQ.1, hPH, hH.eq]
  calc
    _ = Q * H * (P * P) * H * Q := by noncomm_ring
    _ = _ := by rw [hPP]

theorem cross_balance (Q H : M) (hQ : IsProj Q) :
    (Q * H * Q) * (Q * H * Q) + Q * H * (1 - Q) * H * Q = Q * (H * H) * Q := by
  have h : (Q * H * Q) * (Q * H * Q) = Q * H * (Q * Q) * H * Q := by noncomm_ring
  rw [h, hQ.2]
  noncomm_ring

theorem compression_square_cap (Q H : M) (hQ : IsProj Q) (hH : H.IsHermitian)
    (hD : (1 - H * H).PosSemidef) :
    (Q - (Q * H * Q) * (Q * H * Q)).PosSemidef := by
  have he : Q - (Q * H * Q) * (Q * H * Q) =
      Q * (1 - H * H) * Q + ((1 - Q) * H * Q)ᴴ * ((1 - Q) * H * Q) := by
    rw [cross_gram Q H hQ hH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ.2,
      ← cross_balance Q H hQ]
    abel
  have h1 : (Q * (1 - H * H) * Q).PosSemidef := by
    simpa only [hQ.1] using hD.conjTranspose_mul_mul_same Q
  rw [he]
  exact h1.add (Matrix.posSemidef_conjTranspose_mul_self _)

theorem compression_square_trace (Q H : M) (hQ : IsProj Q) (hH : H.IsHermitian)
    (hD : (1 - H * H).PosSemidef) :
    (Q.trace.re - (1 - H * H).trace.re) - ‖(1 - Q) * H * Q‖ ^ 2 ≤
      ((Q * H * Q) * (Q * H * Q)).trace.re := by
  obtain ⟨hP, hPP⟩ := complement_projection Q hQ.1 hQ.2
  have hQle : Q ≤ 1 := Matrix.le_iff.mpr (projection_pos (1 - Q) hP hPP)
  have hDle := traceR_effect_upper (1 - H * H) Q hD hQle
  change (Q * (1 - H * H)).trace.re ≤ (1 - H * H).trace.re at hDle
  have hL : ‖(1 - Q) * H * Q‖ ^ 2 = (Q * H * (1 - Q) * H * Q).trace.re := by
    rw [norm_sq_gram, cross_gram Q H hQ hH]
  have hT : (Q * (H * H) * Q).trace.re = Q.trace.re - (Q * (1 - H * H)).trace.re := by
    rw [Matrix.trace_mul_comm (Q * (H * H)) Q, ← Matrix.mul_assoc, hQ.2,
      Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, sub_sub_cancel]
  have hb := congrArg (fun X : M => X.trace.re) (cross_balance Q H hQ)
  rw [Matrix.trace_add, Complex.add_re, hT, ← hL] at hb
  linarith only [hb, hDle]

variable {r : ℕ}
local notation "JMat" => Matrix n (Fin r) ℂ
local notation "C" => Matrix (Fin r) (Fin r) ℂ

omit [DecidableEq n] in
theorem frame_pull_hermitian (J : JMat) (H : M) (hH : H.IsHermitian) :
    (pull J H).IsHermitian := by
  change (pull J H)ᴴ = pull J H
  simp only [pull, Matrix.conjTranspose_mul, hH.eq, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

omit [DecidableEq n] in
theorem frame_pull_lift (J : JMat) (hJ : Jᴴ * J = 1) (X : C) :
    pull J (lift J X) = X := by
  unfold pull lift
  calc
    _ = (Jᴴ * J) * X * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJ, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq n] in
theorem frame_lift_compression (J : JMat) (Q H : M) (hQJ : J * Jᴴ = Q) :
    lift J (pull J H) = Q * H * Q := by
  rw [← hQJ]
  simp only [lift, pull, Matrix.mul_assoc]

theorem frame_cap (J : JMat) (Q H : M) (hJ : Jᴴ * J = 1) (hQJ : J * Jᴴ = Q)
    (hQ : IsProj Q) (hH : H.IsHermitian) (hD : (1 - H * H).PosSemidef) :
    (1 - pull J H * pull J H).PosSemidef := by
  have hOne : lift J (1 : C) = Q := by rw [lift, Matrix.mul_one, hQJ]
  have hEq : lift J (1 - pull J H * pull J H) = Q - (Q * H * Q) * (Q * H * Q) := by
    rw [lift_sub, lift_mul J hJ, hOne, frame_lift_compression J Q H hQJ]
  have hCap := compression_square_cap Q H hQ hH hD
  rw [← hEq] at hCap
  have hP : (pull J (lift J (1 - pull J H * pull J H))).PosSemidef :=
    hCap.conjTranspose_mul_mul_same J
  rwa [frame_pull_lift J hJ] at hP

omit [DecidableEq n] in
theorem frame_trace_pair (J : JMat) (H : M) (X : C) :
    (H * lift J X).trace = (pull J H * X).trace := by
  unfold lift pull
  calc
    _ = ((H * J * X) * Jᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Jᴴ * (H * J * X)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem trace_square_le_abs {X : C} (hX : X.IsHermitian)
    (hCap : (1 - X * X).PosSemidef) :
    (X * X).trace.re ≤ ∑ i, |hX.eigenvalues i| := by
  let u := hX.eigenvectorUnitary
  let a := hX.eigenvalues
  let W := weight a
  let B := ALTHermitianCoarea.basis u
  have he : B W = X := hX.spectral_theorem.symm
  have hP : (B (1 - W * W)).PosSemidef := by rwa [map_sub, map_one, map_mul, he]
  have hPd : (1 - W * W).PosSemidef :=
    (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := u))).mp hP
  have hEig (i : Fin r) : a i ^ 2 ≤ 1 := by
    have hi := (Complex.nonneg_iff.mp (hPd.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, W, weight, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hi
    simpa only [pow_two] using sub_nonneg.mp hi
  have hTr : (X * X).trace.re = (W * W).trace.re := by
    have h := traceR_basis u (W * W)
    change (B (W * W)).trace.re = _ at h
    rwa [map_mul, he] at h
  rw [hTr, weight_trace_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  have hAbs : |a i| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [sq_abs, one_pow] using hEig i
  have hh := mul_le_mul_of_nonneg_left hAbs (abs_nonneg (a i))
  simpa only [← pow_two, sq_abs, mul_one] using hh

set_option maxHeartbeats 750000 in
-- Transport the selected diagonal-character representation through one frame.
/-- Score in the original ambient trace, with no assumption on the rank of
the complementary corner; the zero corner is included. -/
theorem physical_complement_score (gen : S ↪ F) (hgen : ∀ s, gen s ≠ 0)
    (U : S → unitary M) (P : M) (hP : IsProj P) :
    let Q := 1 - P
    ∃ J : Matrix n (Fin Q.rank) ℂ, ∃ π : Multiplicative F →* unitary (Matrix (Fin Q.rank)
        (Fin Q.rank) ℂ), Jᴴ * J = 1 ∧ J * Jᴴ = Q ∧
      0 ≤ (∑ s, (hermPart (U s) * lift J (π (Multiplicative.ofAdd (gen s)))).trace.re) ∧
      (Q.trace.re - ((∑ s, (1 - hermPart (U s) * hermPart (U s)).trace.re) +
        ∑ s, ‖Q * (U s : M) * P‖ ^ 2) / Fintype.card S) ≤
        ∑ s, (hermPart (U s) * lift J (π (Multiplicative.ofAdd (gen s)))).trace.re := by
  dsimp only
  let Q := 1 - P
  have hQ : IsProj Q := complement_projection P hP.1 hP.2
  obtain ⟨J, hJ, hQJ⟩ := exists_rank_frame Q hQ
  let H (s : S) := hermPart (U s)
  let HQ (s : S) := pull J (H s)
  have hHQ (s : S) : (HQ s).IsHermitian := frame_pull_hermitian J _ (hermPart_hermitian _)
  obtain ⟨π, hπ⟩ := exists_average_score gen hgen HQ hHQ
  have hPull :
      (∑ s, (H s * lift J (π (Multiplicative.ofAdd (gen s)))).trace.re) =
        totalScore gen HQ π := by
    simp only [frame_trace_pair, totalScore, HQ]
  refine ⟨J, π, hJ, hQJ, ?_, ?_⟩
  · change 0 ≤ ∑ s, (H s * lift J (π (Multiplicative.ofAdd (gen s)))).trace.re
    rw [hPull]
    exact (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (by positivity)).trans hπ
  · change Q.trace.re - ((∑ s, (1 - H s * H s).trace.re) +
      ∑ s, ‖Q * (U s : M) * P‖ ^ 2) / Fintype.card S ≤
        ∑ s, (H s * lift J (π (Multiplicative.ofAdd (gen s)))).trace.re
    rw [hPull]
    refine le_trans ?_ hπ
    have hPer (s : S) :
        Q.trace.re - ((1 - H s * H s).trace.re + ‖Q * (U s : M) * P‖ ^ 2) ≤
          ∑ i, |(hHQ s).eigenvalues i| := by
      have hD : (1 - H s * H s).PosSemidef := hermPart_square_le (U s)
      have hCap : (1 - HQ s * HQ s).PosSemidef :=
        frame_cap J Q (H s) hJ hQJ hQ (hermPart_hermitian _) hD
      have hTr : ((Q * H s * Q) * (Q * H s * Q)).trace.re = (HQ s * HQ s).trace.re := by
        rw [← frame_lift_compression J Q (H s) hQJ]
        change (lift J (HQ s) * lift J (HQ s)).trace.re = _
        rw [← lift_mul J hJ, lift_trace J hJ]
      have hLn := hermPart_complementary_leakage (U s) P hP.1 hP.2
      have hB := compression_square_trace Q (H s) hQ (hermPart_hermitian _) hD
      have hPQ : 1 - Q = P := sub_sub_cancel _ _
      rw [hPQ, hTr] at hB
      have ht : Q.trace.re - ((1 - H s * H s).trace.re + ‖Q * (U s : M) * P‖ ^ 2) ≤
          (HQ s * HQ s).trace.re := by
        linarith only [hB, hLn]
      exact ht.trans (trace_square_le_abs (hHQ s) hCap)
    have hSum := Finset.sum_le_sum (s := Finset.univ) fun s _ => hPer s
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_add_distrib] at hSum
    have hCard : (0 : ℝ) < Fintype.card S := by positivity
    apply (le_div_iff₀ hCard).mpr
    have hMul (x y : ℝ) : (x - y / (Fintype.card S : ℝ)) * Fintype.card S =
        Fintype.card S * x - y := by
      field_simp
    rw [hMul]
    exact hSum

end Papers.LowTotalDegree.BCSHalting.CVYFullPhysicalComplement
