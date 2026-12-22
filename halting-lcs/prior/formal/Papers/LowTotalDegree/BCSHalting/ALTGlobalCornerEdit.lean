module

public import Papers.LowTotalDegree.BCSHalting.ALTGlobalCornerUnits
import Mathlib.Tactic

/-! Exact global edit accounting for ALT's paired corner completions.
The two error terms on each retained row have orthogonal right supports. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGlobalCornerEdit

open Matrix Round SlofstraSixRows ALTNormalizedCoarea ALTMatrixCoarea
open ALTTraceCoverage ALTProjectionThreshold ALTLocalPeeling ALTGreedyReducing
open ALTGlobalCornerUnits ALTActualCornerGaps ALTCornerGapFrame CornerWordTransport
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k I : Type} [Fintype d] [DecidableEq d] [Fintype k] [Fintype I]
local notation "M" => Matrix d d ℂ
local notation "comm" => ALTResolventAlgebra.commutator

theorem corner_trace_leak (W : unitary M) (e : M) (he : IsProj e) :
    traceR (e - (e * (W : M) * e)ᴴ * (e * (W : M) * e)) =
      ‖(1 - e) * (W : M) * e‖ ^ 2 := by
  let T : M := 1 - e
  let u : M := W
  let J := u * e
  let B := e * u * e
  have hT : IsProj T := he.one_sub
  have hu : uᴴ * u = 1 := Unitary.coe_star_mul_self W
  have hJ : Jᴴ * J = e := by
    unfold J
    rw [Matrix.conjTranspose_mul, he.1, ← Matrix.mul_assoc, Matrix.mul_assoc e uᴴ u, hu,
      Matrix.mul_one, he.2]
  have hB : Jᴴ * e * J = Bᴴ * B := by
    unfold J B
    simp only [Matrix.conjTranspose_mul, he.1]
    calc
      _ = (e * uᴴ) * e * u * e := by noncomm_ring
      _ = (e * uᴴ) * (e * e) * u * e := by rw [he.2]
      _ = _ := by noncomm_ring
  have heq : Jᴴ * T * J = e - Bᴴ * B := by
    change Jᴴ * (1 - e) * J = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hJ, hB]
  change traceR (e - Bᴴ * B) = ‖T * u * e‖ ^ 2
  rw [Matrix.mul_assoc T u e, frobenius_sq_trace]
  change traceR (e - Bᴴ * B) = traceR ((T * J)ᴴ * (T * J))
  calc
    _ = traceR ((Jᴴ * T) * (T * J)) := by
      rw [← Matrix.mul_assoc (Jᴴ * T), Matrix.mul_assoc Jᴴ T T, hT.2, heq]
    _ = _ := by
      have h : (T * J)ᴴ = Jᴴ * T := by rw [Matrix.conjTranspose_mul, hT.1]
      rw [h]

theorem retained_row_error (W : unitary M) (e : M) (he : IsProj e) (C : CornerUnitary e)
    (hCost : ‖C.val - e * (W : M) * e‖ ^ 2 =
      traceR (e - (e * (W : M) * e)ᴴ * (e * (W : M) * e))) :
    ‖e * (W : M) - C.val‖ ^ 2 = ‖comm (W : M) e‖ ^ 2 := by
  let u : M := W
  let A := e * u * (1 - e)
  let B := e * u * e - C.val
  have hAB : e * u - C.val = A + B := by
    unfold A B
    noncomm_ring
  have hORTH : B * Aᴴ = 0 := by
    have hT := he.one_sub.1
    have hBT : B * (1 - e) = 0 := by
      unfold B
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc (e * u) e e,
        he.2, C.right, sub_self]
    unfold A
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hT, he.1,
      ← Matrix.mul_assoc B (1 - e), hBT, Matrix.zero_mul]
  change ‖e * u - C.val‖ ^ 2 = _
  rw [hAB, norm_sq_add_of_right _ _ hORTH, norm_comm_boundary u e he]
  change ‖e * u * (1 - e)‖ ^ 2 + ‖B‖ ^ 2 =
    ‖(1 - e) * u * e‖ ^ 2 + ‖e * u * (1 - e)‖ ^ 2
  unfold B
  rw [norm_sub_rev, hCost, corner_trace_leak W e he, add_comm]

theorem exceptional_row_error (W : unitary M) (e : M) (he : IsProj e) :
    ‖e * (W : M) - e‖ ^ 2 ≤ 4 * traceR e := by
  have h := norm_sub_le (e * (W : M)) e
  rw [frobenius_mul_unitary W e, ← two_mul] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, frobenius_sq_trace e, he.1, he.2] at hs
  simpa only [traceR, show (2 : ℝ) ^ 2 = 4 by norm_num] using hs

theorem norm_sq_rows (P : I → M) (hP : ∀ i, IsProj (P i))
    (hO : ∀ i j, i ≠ j → P i * P j = 0) (hS : ∑ i, P i = 1) (X : M) :
    ‖X‖ ^ 2 = ∑ i, ‖P i * X‖ ^ 2 := by
  have h := norm_sum_orthogonal (fun i => P i * X) (by
    intro i j hij
    simp only [Matrix.conjTranspose_mul, (hP i).1]
    calc
      _ = Xᴴ * (P i * P j) * X := by noncomm_ring
      _ = _ := by rw [hO i j hij, Matrix.mul_zero, Matrix.zero_mul])
  rw [← Matrix.sum_mul, hS, Matrix.one_mul] at h
  exact h

theorem assembled_edit (W : unitary M)
    {m : ℕ} (Z : Fin m → M) (hZ : ∀ i, IsProj (Z i))
    (hO : ∀ i j, i ≠ j → Z i * Z j = 0)
    (C : ∀ i, CornerUnitary (withComplement Z i))
    (h0 : (C 0).val = (1 - ∑ i, Z i))
    (hCost : ∀ i : Fin m,
      ‖(C i.succ).val - Z i * (W : M) * Z i‖ ^ 2 =
        traceR (Z i - (Z i * (W : M) * Z i)ᴴ * (Z i * (W : M) * Z i))) :
    let H := complement_partition Z hZ hO
    ‖(W : M) - (assembled (withComplement Z) C H.2.1 H.2.2 : M)‖ ^ 2 ≤
      (∑ i, ‖comm (W : M) (Z i)‖ ^ 2) + 4 * traceR (1 - ∑ i, Z i) := by
  let P := withComplement Z
  let H := complement_partition Z hZ hO
  let u : M := W
  let A : M := assembled P C H.2.1 H.2.2
  change ‖u - A‖ ^ 2 ≤ _
  rw [norm_sq_rows P H.1 H.2.1 H.2.2, Fin.sum_univ_succ]
  have hRow (i) : P i * (u - A) = P i * u - (C i).val := by
    rw [Matrix.mul_sub, assembled_left P C H.2.1 H.2.2 i]
  have hRow0 : ‖P 0 * (u - A)‖ ^ 2 ≤ 4 * traceR (1 - ∑ i, Z i) := by
    rw [hRow, h0]
    exact exceptional_row_error W _ (H.1 0)
  have hRow1 (i : Fin m) : ‖P i.succ * (u - A)‖ ^ 2 = ‖comm u (Z i)‖ ^ 2 := by
    rw [hRow]
    exact retained_row_error W (Z i) (hZ i) (C i.succ) (hCost i)
  simp_rw [hRow1]
  linarith only [hRow0]

def localFilled {m : ℕ} (W : k → unitary M) (κ : ℝ) (Z : Fin m → M)
    (hZ : ∀ i, IsProj (Z i)) (hO : ∀ i j, i ≠ j → Z i * Z j = 0)
    (G : ∀ i, SplitGap W (Z i) κ) (j : k × Bool) :
    ∀ i : Fin (m + 1), CornerUnitary (withComplement Z i) :=
  let H := complement_partition Z hZ hO
  Fin.cases (CornerWordTransport.identity (withComplement Z 0) (H.1 0).1 (H.1 0).2)
      (fun i => pairChoose (G i).plus (G i).minus j)

def filledUnits {m : ℕ} (W : k → unitary M) (κ : ℝ) (Z : Fin m → M)
    (hZ : ∀ i, IsProj (Z i)) (hO : ∀ i j, i ≠ j → Z i * Z j = 0)
    (G : ∀ i, SplitGap W (Z i) κ) (j : k × Bool) : unitary M :=
  let H := complement_partition Z hZ hO
  assembled (withComplement Z) (localFilled W κ Z hZ hO G j) H.2.1 H.2.2

set_option maxHeartbeats 900000 in
-- Normalization and reordering of the finite double energy sums.
theorem filled_edit_bound [Nonempty d] [Nonempty k] {m : ℕ} (W : k → unitary M)
    (κ : ℝ) (Z : Fin m → M) (hZ : ∀ i, IsProj (Z i))
    (hO : ∀ i j, i ≠ j → Z i * Z j = 0) (G : ∀ i, SplitGap W (Z i) κ) :
    (∑ j : k × Bool, ‖(W j.1 : M) - (filledUnits W κ Z hZ hO G j : M)‖ ^ 2 /
        Fintype.card d) ≤
      8 * (Fintype.card k : ℝ) * (∑ i, normalizedEnergy W (Z i)) +
        8 * (Fintype.card k : ℝ) * normalizedTrace (1 - ∑ i, Z i) := by
  let T : M := 1 - ∑ i, Z i
  let E (j : k) := ∑ i, ‖comm (W j : M) (Z i)‖ ^ 2
  have h (j : k × Bool) : ‖(W j.1 : M) - (filledUnits W κ Z hZ hO G j : M)‖ ^ 2 ≤
      E j.1 + 4 * traceR T := by
    apply assembled_edit (W j.1) Z hZ hO (localFilled W κ Z hZ hO G j) rfl
    intro i
    change ‖(pairChoose (G i).plus (G i).minus j).val - Z i * (W j.1 : M) * Z i‖ ^ 2 = _
    cases hj : j.2
    · simpa [pairChoose, hj]
        using (G i).minus_cost j.1
    · simpa [pairChoose, hj]
        using (G i).plus_cost j.1
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (k × Bool))) fun j _ => h j
  have hd : 0 < (Fintype.card d : ℝ) := by positivity
  have hk : 0 < (Fintype.card k : ℝ) := by positivity
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right hSum hd.le).trans_eq ?_
  have hRaw : (∑ j : k × Bool, (E j.1 + 4 * traceR T)) =
      2 * (∑ j, E j) + 8 * (Fintype.card k : ℝ) * traceR T := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, mul_add,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hRaw]
  change (2 * (∑ j, E j) + 8 * (Fintype.card k : ℝ) * traceR T) / Fintype.card d =
      _ + 8 * (Fintype.card k : ℝ) * (traceR T / Fintype.card d)
  unfold normalizedEnergy ALTMatrixCoarea.energy denom E ALTResolventAlgebra.commutator
  rw [← Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  field_simp
  ring


end Papers.LowTotalDegree.BCSHalting.ALTGlobalCornerEdit
