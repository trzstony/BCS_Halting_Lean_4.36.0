module

public import Papers.LowTotalDegree.BCSHalting.ALTTheorem34
public import Papers.LowTotalDegree.BCSHalting.ALTOrthogonalPieces
public import Papers.LowTotalDegree.BCSHalting.ALTResolventIncrementEnergy
import Mathlib.Tactic

/-! Rectangular Frobenius estimates and the energy budget for the
subequivalence pieces of a block-reducing partial isometry. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTRectEnergy

open Matrix Round ALTTraceCoverage ALTPartitionStretch ALTPartitionRound
open ALTTheorem34 ALTMatrixCoarea ALTNormalizedCoarea ALTResolventIncrementEnergy
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

theorem rect_adj_sq (X : Matrix α β ℂ) : ‖Xᴴ‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [square_rectangle_trace, square_rectangle_trace, Matrix.conjTranspose_conjTranspose]
  exact congrArg Complex.re (Matrix.trace_mul_comm _ _)

theorem rect_left_mul_sq_le [DecidableEq β]
    (X : Matrix α β ℂ) (Y : Matrix β γ ℂ) (hX : (1 - Xᴴ * X).PosSemidef) :
    ‖X * Y‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
  rw [square_rectangle_trace, square_rectangle_trace, Matrix.conjTranspose_mul]
  have hp := (hX.conjTranspose_mul_mul_same Y).trace_nonneg
  have h := (Complex.nonneg_iff.mp hp).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
    Matrix.mul_assoc] at h
  simpa only [traceR, Matrix.mul_assoc] using (sub_nonneg.mp h)

theorem rect_right_mul_sq_le [DecidableEq β]
    (X : Matrix α β ℂ) (Y : Matrix β γ ℂ) (hY : (1 - Y * Yᴴ).PosSemidef) :
    ‖X * Y‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  have hh : (1 - (Yᴴ)ᴴ * Yᴴ).PosSemidef := by simpa using hY
  have h := rect_left_mul_sq_le Yᴴ Xᴴ hh
  rwa [← Matrix.conjTranspose_mul, rect_adj_sq, rect_adj_sq] at h

theorem rect_sum_left_sq {j : Type} [Fintype j] [DecidableEq β]
    (J : j → Matrix α β ℂ) (Y : Matrix β γ ℂ)
    (hJ : (∑ i, (J i)ᴴ * J i) = 1) :
    (∑ i, ‖J i * Y‖ ^ 2) = ‖Y‖ ^ 2 := by
  simp_rw [square_rectangle_trace, Matrix.conjTranspose_mul]
  unfold traceR
  rw [← Complex.re_sum, ← Matrix.trace_sum]
  have he : (∑ i, Yᴴ * (J i)ᴴ * (J i * Y)) =
      Yᴴ * (∑ i, (J i)ᴴ * J i) * Y := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.mul_assoc]
  rw [he, hJ, Matrix.mul_one]

theorem norm_add_sq {X : Type} [SeminormedAddCommGroup X] (A B : X) :
    ‖A + B‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
  nlinarith [sq_nonneg (‖A‖ - ‖B‖)]

variable {h k j s : Type} [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k]
  [Fintype j] [Fintype s]

local notation "H" => Matrix h h ℂ
local notation "K" => Matrix k k ℂ
local notation "A" => Matrix k h ℂ

theorem pieces_energy_per_generator (U : unitary H) (V : unitary K) (Z : A)
    (hZ : IsProj (Zᴴ * Z)) (E : j → K) (hE : Partition E)
    (J : j → Matrix h k ℂ) (hJ : ∀ i, (J i)ᴴ * J i = E i) (q : j → H)
    (hDiff : ∀ i, ‖(U : H) * J i - J i * (V : K)‖ ^ 2 ≤
      ‖(U : H) * q i - q i * (U : H)‖ ^ 2) :
    (∑ i, ‖(U : H) * (J i * Z) - (J i * Z) * (U : H)‖ ^ 2) ≤
      2 * ((∑ i, ‖(U : H) * q i - q i * (U : H)‖ ^ 2) +
        ‖(V : K) * Z - Z * (U : H)‖ ^ 2) := by
  let T := (V : K) * Z - Z * (U : H)
  have hR : IsProj (Z * Zᴴ) := by
    refine ⟨(Matrix.posSemidef_self_mul_conjTranspose Z).isHermitian.eq, ?_⟩
    calc
      _ = Z * (Zᴴ * Z) * Zᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_source_rect _ Z hZ rfl]
  have hTerm (i : j) :
      ‖(U : H) * (J i * Z) - (J i * Z) * (U : H)‖ ^ 2 ≤
        2 * (‖(U : H) * q i - q i * (U : H)‖ ^ 2 + ‖J i * T‖ ^ 2) := by
    have he : (U : H) * (J i * Z) - (J i * Z) * (U : H) =
        ((U : H) * J i - J i * (V : K)) * Z + J i * T := by
      unfold T
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [he]
    refine (norm_add_sq _ _).trans ?_
    have hA := (rect_right_mul_sq_le ((U : H) * J i - J i * (V : K)) Z
      hR.one_sub.posSemidef).trans (hDiff i)
    gcongr
  have hS := Finset.sum_le_sum (s := Finset.univ) fun i _ => hTerm i
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    rect_sum_left_sq J T (by simp only [hJ, hE.complete])] at hS
  exact hS

theorem pieces_energy (U : s → unitary H) (V : s → unitary K) (Z : A)
    (hZ : IsProj (Zᴴ * Z)) (E : j → K) (hE : Partition E)
    (J : j → Matrix h k ℂ) (hJ : ∀ i, (J i)ᴴ * J i = E i) (q : j → H)
    (hDiff : ∀ l i, ‖(U l : H) * J i - J i * (V l : K)‖ ^ 2 ≤
      ‖(U l : H) * q i - q i * (U l : H)‖ ^ 2) :
    (∑ i, normalizedEnergy U (J i * Z)) ≤
      2 * (∑ i, normalizedEnergy U (q i)) + 2 * intertwining U V Z := by
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    pieces_energy_per_generator (U l) (V l) Z hZ E hE J hJ q (hDiff l)
  let B : ℝ := 4 * Fintype.card s * Fintype.card h
  have hB : 0 ≤ B := by unfold B; positivity
  have hRaw :
      (∑ i, ∑ l, ‖(U l : H) * (J i * Z) - (J i * Z) * (U l : H)‖ ^ 2) ≤
        2 * ((∑ i, ∑ l, ‖(U l : H) * q i - q i * (U l : H)‖ ^ 2) +
          ∑ l, ‖(V l : K) * Z - Z * (U l : H)‖ ^ 2) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset j))]
    have hh : (∑ i, ∑ l, ‖(U l : H) * q i - q i * (U l : H)‖ ^ 2) =
        ∑ l, ∑ i, ‖(U l : H) * q i - q i * (U l : H)‖ ^ 2 := Finset.sum_comm
    rw [hh]
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib] using hSum
  have hh := div_le_div_of_nonneg_right hRaw hB
  unfold normalizedEnergy energy denom intertwining
  simp only [← Finset.sum_div]
  simpa only [B, mul_div_assoc, add_div, mul_add] using hh

end Papers.LowTotalDegree.BCSHalting.ALTRectEnergy
