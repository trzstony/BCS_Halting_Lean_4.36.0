module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyCorrection
import Mathlib.Tactic

/-! Local matrix energy for ALT Lemma 4.2. The boundary budget for a
new removal is its compressed energy in the actual remaining corner. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTLocalPeeling

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea
open ALTLowTransport ALTProjectionThreshold ALTRectEnergy
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
local notation "M" => Matrix d d ℂ
local notation "comm" => ALTResolventAlgebra.commutator

def compressedEnergy (U : k → unitary M) (P X : M) : ℝ :=
  (∑ j, ‖comm (P * (U j : M) * P) X‖ ^ 2) / denom d k

omit [DecidableEq d] in
theorem subproj (P F : M) (hP : IsProj P) (hF : IsProj F) (hFP : F ≤ P) :
    IsProj (P - F) := by
  have hL := support_left P F hP hF hFP
  have hR := support_right P F hP hF hFP
  refine ⟨by rw [Matrix.conjTranspose_sub, hP.1, hF.1], ?_⟩
  simp only [Matrix.sub_mul, Matrix.mul_sub, hP.2, hF.2, hL, hR]
  abel

omit [DecidableEq d] in
theorem subproj_le (P F : M) (hF : IsProj F) : P - F ≤ P :=
  sub_le_self _ hF.posSemidef.nonneg

omit [DecidableEq d] in
theorem proj_add (F p : M) (hF : IsProj F) (hp : IsProj p) (hFp : F * p = 0) :
    IsProj (F + p) := by
  have hpF : p * F = 0 := by
    simpa only [Matrix.conjTranspose_mul, hF.1, hp.1, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hFp
  exact ⟨by rw [Matrix.conjTranspose_add, hF.1, hp.1], by
    simp only [Matrix.add_mul, Matrix.mul_add, hFp, hpF, hF.2, hp.2, add_zero, zero_add]⟩

theorem norm_sq_add_of_left (A B : M) (h : Bᴴ * A = 0) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [← sub_neg_eq_add, PolarCornerError.square_difference, norm_neg,
    Matrix.conjTranspose_neg, Matrix.neg_mul, h, neg_zero, Matrix.trace_zero,
    Complex.zero_re, mul_zero, sub_zero]

theorem norm_sq_add_of_right (A B : M) (h : B * Aᴴ = 0) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [← rect_adj_sq (A + B), Matrix.conjTranspose_add, norm_sq_add_of_left,
    rect_adj_sq, rect_adj_sq]
  rwa [Matrix.conjTranspose_conjTranspose]

theorem compressed_boundary (u P X : M)
    (hP : IsProj P) (hX : IsProj X) (hXP : X ≤ P) :
    ‖comm (P * u * P) X‖ ^ 2 =
      ‖(P - X) * u * X‖ ^ 2 + ‖X * u * (P - X)‖ ^ 2 := by
  have hPX := support_left P X hP hX hXP
  have hXPr := support_right P X hP hX hXP
  have hXC : X * (P - X) = 0 := by rw [Matrix.mul_sub, hXPr, hX.2, sub_self]
  have hEq : comm (P * u * P) X = (P - X) * u * X - X * u * (P - X) := by
    unfold ALTResolventAlgebra.commutator
    rw [Matrix.mul_assoc (P * u), hPX, ← Matrix.mul_assoc X (P * u),
      ← Matrix.mul_assoc X P u, hXPr]
    noncomm_ring
  have hCross : (X * u * (P - X))ᴴ * ((P - X) * u * X) = 0 := by
    have hC := (subproj P X hP hX hXP).1
    calc
      _ = ((P - X) * uᴴ) * (X * (P - X)) * u * X := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hC, hX.1]
        noncomm_ring
      _ = _ := by rw [hXC, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  rw [hEq, PolarCornerError.square_difference, hCross, Matrix.trace_zero, Complex.zero_re,
    mul_zero, sub_zero]

set_option maxHeartbeats 900000 in
-- Coercions into the ambient Frobenius norm.
theorem compressed_eq_global (U : k → unitary M) (P X : M) (hP : IsProj P)
    (hX : IsProj X) (hXP : X ≤ P) (hU : ∀ j, (U j : M) * P = P * (U j : M)) :
    compressedEnergy U P X = normalizedEnergy U X := by
  unfold compressedEnergy normalizedEnergy energy ALTResolventAlgebra.commutator
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hPX := support_left P X hP hX hXP
  have hXP' := support_right P X hP hX hXP
  let u : M := U j
  have hL : (P * u * P) * X = u * X := by
    rw [Matrix.mul_assoc (P * u), hPX, show P * u = u * P from (hU j).symm,
      Matrix.mul_assoc, hPX]
  have hR : X * (P * u * P) = X * u := by
    rw [← Matrix.mul_assoc X (P * u), ← Matrix.mul_assoc X P u, hXP',
      Matrix.mul_assoc X u P, show u * P = P * u from hU j, ← Matrix.mul_assoc, hXP']
  change ‖(P * u * P) * X - X * (P * u * P)‖ ^ 2 = ‖u * X - X * u‖ ^ 2
  exact congrArg (fun T : M => ‖T‖ ^ 2) (congrArg₂ (· - ·) hL hR)

theorem complementary_energy (U : k → unitary M) (P X : M)
    (hU : ∀ j, (U j : M) * P = P * (U j : M)) :
    normalizedEnergy U (P - X) = normalizedEnergy U X := by
  unfold normalizedEnergy energy
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_sub, Matrix.sub_mul, hU j]
  rw [show (P * (U j : M) - (U j : M) * X) - (P * (U j : M) - X * (U j : M)) =
    -((U j : M) * X - X * (U j : M)) by abel, norm_neg]

theorem peel_step (U : k → unitary M) (P F p : M) (hP : IsProj P) (hF : IsProj F)
    (hp : IsProj p) (hFP : F ≤ P) (hpQ : p ≤ P - F)
    (hU : ∀ j, (U j : M) * P = P * (U j : M)) :
    IsProj (F + p) ∧ F + p ≤ P ∧
      normalizedEnergy U (F + p) ≤ normalizedEnergy U F + compressedEnergy U (P - F) p := by
  let Q := P - F
  have hQ : IsProj Q := subproj P F hP hF hFP
  have hpP := hpQ.trans (subproj_le P F hF)
  have hPF := support_left P F hP hF hFP
  have hPp := support_left P p hP hp hpP
  have hQp := support_left Q p hQ hp hpQ
  have hFp : F * p = 0 := by
    change (P - F) * p = p at hQp
    rw [Matrix.sub_mul, hPp, sub_eq_self] at hQp
    exact hQp
  have hpF : p * F = 0 := by
    simpa only [Matrix.conjTranspose_mul, hF.1, hp.1, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hFp
  have hY := proj_add F p hF hp hFp
  have hYP : F + p ≤ P :=
    ALTOrthogonalPieces.subprojection_le P (F + p) hP hY (by rw [Matrix.mul_add, hPF, hPp])
  refine ⟨hY, hYP, ?_⟩
  rw [← compressed_eq_global U P (F + p) hP hY hYP hU,
    ← compressed_eq_global U P F hP hF hFP hU]
  unfold compressedEnergy
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by unfold denom; positivity)
  apply Finset.sum_le_sum
  intro j _
  let u : M := U j
  let C := Q - p
  have hC : IsProj C := subproj Q p hQ hp hpQ
  have hCQ : C ≤ Q := subproj_le Q p hp
  have hQC := support_left Q C hQ hC hCQ
  have hCQ' := support_right Q C hQ hC hCQ
  have hPYS : P - (F + p) = C := by unfold C Q; abel
  rw [compressed_boundary u P (F + p) hP hY hYP, compressed_boundary u P F hP hF hFP,
    compressed_boundary u Q p hQ hp hpQ, hPYS]
  change ‖C * u * (F + p)‖ ^ 2 + ‖(F + p) * u * C‖ ^ 2 ≤
    ‖Q * u * F‖ ^ 2 + ‖F * u * Q‖ ^ 2 + (‖C * u * p‖ ^ 2 + ‖p * u * C‖ ^ 2)
  rw [Matrix.mul_add, norm_sq_add_of_right, Matrix.add_mul, Matrix.add_mul, norm_sq_add_of_left]
  · have hLeft : ‖C * u * F‖ ^ 2 ≤ ‖Q * u * F‖ ^ 2 := by
      have h := rect_left_mul_sq_le C (Q * u * F)
        (by simpa only [hC.1, hC.2] using hC.one_sub.posSemidef)
      simpa only [← Matrix.mul_assoc C, hCQ'] using h
    have hRight : ‖F * u * C‖ ^ 2 ≤ ‖F * u * Q‖ ^ 2 := by
      have h := rect_right_mul_sq_le (F * u * Q) C
        (by simpa only [hC.1, hC.2] using hC.one_sub.posSemidef)
      simpa only [Matrix.mul_assoc (F * u), hQC] using h
    linarith only [hLeft, hRight]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hp.1, hC.1]
    calc
      _ = C * uᴴ * (p * F) * u * C := by noncomm_ring
      _ = _ := by rw [hpF, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF.1, hC.1]
    calc
      _ = C * u * (p * F) * uᴴ * C := by noncomm_ring
      _ = _ := by rw [hpF, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

end Papers.LowTotalDegree.BCSHalting.ALTLocalPeeling
