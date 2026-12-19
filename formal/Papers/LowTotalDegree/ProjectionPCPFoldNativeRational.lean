module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeScore
import Mathlib.Tactic

/-! Interpret the exact native list score as the checked projection game's
rational Bell coefficients. Missing zero-weight edges need not appear in
the projection support, and no zero signed values are sampled. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeRational

open Finset QuantumParallelRepetition
open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORNative
open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeScore
open ProjectionPCPCompactXORRational ProjectionPCPCompactXOR

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The exact repetition support relation needed by the backend. The list can
omit every zero-weight edge, and its native order is irrelevant to the score.
No quantum-strategy, positivity, or normalized score premise occurs here. -/
structure WireSupport (k D : ℕ) (p : List Row) (S : Finset (X × Y))
    (t : X × Y → List Row) (w : X → Y → ℚ) (π : X → Y → Alice k → Bob k) : Prop where
  enumerate : ∀ f : List Row → ℚ, ((tuples p k).map f).sum = ∑ e ∈ S, f (t e)
  absent_zero : ∀ e ∉ S, w e.1 e.2 = 0
  numerator : ∀ e ∈ S, (tupleNumerator (t e) : ℚ) / (D : ℚ) ^ k = w e.1 e.2
  project : ∀ e ∈ S, columnProjection (rowColumns k (t e)) = π e.1 e.2

omit [DecidableEq X] [DecidableEq Y] in
theorem nativeScore_eq_rationalCoefficient {k D : ℕ} {r : ℚ} (K : FixedKernel k r)
    (hD : 0 < D) (p : List Row) (S : Finset (X × Y)) (t : X × Y → List Row)
    (w : X → Y → ℚ) (π : X → Y → Alice k → Bob k)
    (h : WireSupport k D p S t w π) (corr : Questions → ℚ) :
    nativeScore (compile K p) corr =
      ∑ q : Displayed (X × Y) (0 : Alice k) (0 : Bob k),
        rationalCoefficient π 0 0 w r q * corr (foldedQuestions (t q.1) q.2) := by
  classical
  have hraw (e : X × Y) (he : e ∈ S) (q : Reps k) :
      unnormalizedRational r D (t e) q = rationalRaw π 0 0 w r (e, q) := by
    rw [unnormalizedRational, h.numerator e he, h.project e he]
    rfl
  have hz (e : X × Y) (he : e ∉ S) (q : Reps k) :
      rationalRaw π 0 0 w r (e, q) = 0 := by
    simp [rationalRaw, h.absent_zero e he]
  have hnum :
      (∑ e ∈ S, ∑ q : Reps k, unnormalizedRational r D (t e) q * corr (foldedQuestions (t e) q)) =
      ∑ q : Displayed (X × Y) (0 : Alice k) (0 : Bob k),
        rationalRaw π 0 0 w r q * corr (foldedQuestions (t q.1) q.2) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ e ∈ S, ∑ q : Reps k,
          rationalRaw π 0 0 w r (e,q) * corr (foldedQuestions (t e) q) :=
        sum_congr rfl fun e he => sum_congr rfl fun q _ => by rw [hraw e he]
      _ = _ := sum_subset (subset_univ S) (fun e _ hn => by simp [hz e hn])
  have habs :
      (∑ e ∈ S, ∑ q : Reps k, |unnormalizedRational r D (t e) q|) =
      ∑ q : Displayed (X × Y) (0 : Alice k) (0 : Bob k), |rationalRaw π 0 0 w r q| := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ e ∈ S, ∑ q : Reps k, |rationalRaw π 0 0 w r (e,q)| :=
        sum_congr rfl fun e he => sum_congr rfl fun q _ => by rw [hraw e he]
      _ = _ := sum_subset (subset_univ S) (fun e _ hn => by simp [hz e hn])
  rw [compile_score_exact K D hD, rationalScore, h.enumerate, h.enumerate, hnum, habs]
  simp only [rationalCoefficient, div_mul_eq_mul_div, ← sum_div]

theorem nativeScore_cast_eq_bell {k D : ℕ} {r : ℚ} (K : FixedKernel k r)
    (hD : 0 < D) (p : List Row) (S : Finset (X × Y)) (t : X × Y → List Row)
    (w : X → Y → ℚ) (π : X → Y → Alice k → Bob k)
    (h : WireSupport k D p S t w π) (corr : Questions → ℚ)
    (G : Game X Y (Alice k) (Bob k)) (hw : ∀ x y, G.questionWeight x y = (w x y : ℝ)) :
    (nativeScore (compile K p) corr : ℝ) =
      ∑ q : Displayed (X × Y) (0 : Alice k) (0 : Bob k),
        coefficient G π 0 0 (r : ℝ) q * (corr (foldedQuestions (t q.1) q.2) : ℝ) := by
  rw [nativeScore_eq_rationalCoefficient K hD p S t w π h corr, Rat.cast_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Rat.cast_mul, rationalCoefficient_cast G π 0 0 w r hw]

end Papers.LowTotalDegree.ProjectionPCPFoldNativeRational
