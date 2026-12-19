module

public import Papers.LowTotalDegree.BCSHalting.UniformTupleCollisions
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

/-! The Hilbert and ordered-tuple part of §7's fixed-span angle
estimate. Geometric group facts are the explicit hypotheses:
exceptional generator columns, commuting invariant projection,
orthogonality of disjoint residuals, and matching disjoint-pair
inner products. The Kazhdan constant is supplied as a lower bound
on movement of the projected average. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.FixedSpanAngleAveraging

open WeightedHilbertAngles UniformTupleCollisions
open scoped BigOperators InnerProductSpace

variable {K L X G H : Type*} [Fintype K] [Fintype L] [Fintype X]
  [Fintype (K ↪ X)] [Fintype (L ↪ X)] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def overlap (f : K ↪ X) (g : L ↪ X) : Prop := ∃ a b, f a = g b

def tupleAverage (v : (K ↪ X) → H) : H := average (fun _ => weight K X) v

theorem tupleAverage_sub (v u : (K ↪ X) → H) :
    tupleAverage (fun f => v f - u f) = tupleAverage v - tupleAverage u := by
  simp only [tupleAverage, average, smul_sub, Finset.sum_sub_distrib]

theorem tupleAverage_clm (v : (K ↪ X) → H) (P : H →L[ℝ] H) :
    tupleAverage (fun f => P (v f)) = P (tupleAverage v) := by
  simp only [tupleAverage, average, map_sum, map_smul]

/-- The complementary-block generators move the projected mean by
at most (2k/m), since only tuples containing a generator column
can move. A Kazhdan bound of (c/\sqrt m) then gives (2k/(c\sqrt m)). -/
theorem projected_average_bound [Nonempty (K ↪ X)] (v : (K ↪ X) → H)
    (hNorm : ∀ f, ‖v f‖ ≤ 1) (P : H →L[ℝ] H)
    (hContraction : ∀ x, ‖P x‖ ≤ ‖x‖) (U : G → H →ₗᵢ[ℝ] H) (col : G → X)
    (hComm : ∀ g x, U g (P x) = P (U g x))
    (hFix : ∀ g f, (∀ a, f a ≠ col g) → U g (v f) = v f)
    (c : ℝ) (hc : 0 < c)
    (hKazhdan : ∃ g, (c / Real.sqrt (Fintype.card X)) * ‖P (tupleAverage v)‖ ≤
      ‖U g (P (tupleAverage v)) - P (tupleAverage v)‖) :
    ‖P (tupleAverage v)‖ ≤
      2 * Fintype.card K / (c * Real.sqrt (Fintype.card X)) := by
  classical
  obtain ⟨g, hg⟩ := hKazhdan
  let _ : Nonempty X := ⟨col g⟩
  have hm : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs := Real.sqrt_pos.2 hm
  have hMv : ‖U g (tupleAverage v) - tupleAverage v‖ ≤
      2 * ((Fintype.card K : ℝ) / Fintype.card X) :=
    (average_move (fun _ => weight K X) (fun _ => weight_nonneg K X) v hNorm
      (U g) (fun f => ∃ a, f a = col g)
      (fun f hf => hFix g f (fun a ha => hf ⟨a, ha⟩))).trans
      (mul_le_mul_of_nonneg_left (hit_column (K := K) (col g)) (by norm_num))
  have hproj : ‖U g (P (tupleAverage v)) - P (tupleAverage v)‖ ≤
      2 * ((Fintype.card K : ℝ) / Fintype.card X) := by
    rw [hComm, ← map_sub]
    exact (hContraction _).trans hMv
  have h := mul_le_mul_of_nonneg_right (hg.trans hproj) hm.le
  have hsq : Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card X) = Fintype.card X := by
    rw [← pow_two, Real.sq_sqrt hm.le]
  apply (le_div_iff₀ (mul_pos hc hs)).2
  calc
    _ = (c / Real.sqrt (Fintype.card X) * ‖P (tupleAverage v)‖) *
        (Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card X)) := by
      field_simp
    _ = (c / Real.sqrt (Fintype.card X) * ‖P (tupleAverage v)‖) * Fintype.card X := by rw [hsq]
    _ ≤ _ := by
      convert h using 1
      field_simp

/-- With disjoint residuals orthogonal, the residual mean has squared norm
at most (k^2/m); adding the projected mean by Pythagoras gives the
stated squared norm bound for the full average. -/
theorem tuple_average_sq_bound [Nonempty (K ↪ X)] (v : (K ↪ X) → H)
    (hNorm : ∀ f, ‖v f‖ ≤ 1) (P : Submodule ℝ H) [P.HasOrthogonalProjection]
    (hOrth : ∀ f g : K ↪ X, ¬ overlap f g →
      ⟪v f - P.starProjection (v f), v g - P.starProjection (v g)⟫_ℝ = 0)
    (c : ℝ) (hc : 0 < c) (hm : 0 < (Fintype.card X : ℝ))
    (hProj : ‖P.starProjection (tupleAverage v)‖ ≤
      2 * Fintype.card K / (c * Real.sqrt (Fintype.card X))) :
    ‖tupleAverage v‖ ^ 2 ≤ (1 + 4 / c ^ 2) * (Fintype.card K : ℝ) ^ 2 / Fintype.card X := by
  classical
  let rest (f : K ↪ X) := v f - P.starProjection (v f)
  have hSub (x : H) : x - P.starProjection x = Pᗮ.starProjection x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (P.starProjection_add_starProjection_orthogonal x).symm
  have hRestNorm (f : K ↪ X) : ‖rest f‖ ≤ 1 :=
    (by change ‖v f - P.starProjection (v f)‖ ≤ ‖v f‖
        rw [hSub]
        exact Pᗮ.norm_starProjection_apply_le (v f) : ‖rest f‖ ≤ ‖v f‖).trans (hNorm f)
  have hRest : ‖tupleAverage rest‖ ^ 2 ≤
      (Fintype.card K : ℝ) ^ 2 / Fintype.card X := by
    have h := residual_average_bound (fun _ : K ↪ X => weight K X) rest overlap
      (fun _ => weight_nonneg K X) hRestNorm hOrth
    rw [show (@overlap K K X) = (fun f g => ∃ a b, f a = g b) from rfl] at h
    exact h.trans (by simpa only [pow_two] using intersection_bound (K := K) (L := K) (X := X))
  have hRestMean : tupleAverage rest = tupleAverage v - P.starProjection (tupleAverage v) := by
    rw [show rest = (fun f => v f - P.starProjection (v f)) from rfl,
      tupleAverage_sub, tupleAverage_clm]
  have hPythag : ‖tupleAverage v‖ ^ 2 =
      ‖P.starProjection (tupleAverage v)‖ ^ 2 + ‖tupleAverage rest‖ ^ 2 := by
    rw [P.norm_sq_eq_add_norm_sq_starProjection, hRestMean, hSub]
  rw [hPythag]
  have hprojSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hProj
  calc
    _ ≤ (2 * Fintype.card K / (c * Real.sqrt (Fintype.card X))) ^ 2 +
        (Fintype.card K : ℝ) ^ 2 / Fintype.card X := add_le_add hprojSq hRest
    _ = _ := by
      rw [div_pow, mul_pow c, Real.sq_sqrt hm.le]
      ring

private theorem norm_product_of_sq (m k ell C u v : ℝ)
    (hm : 0 < m) (hk : 0 ≤ k) (hl : 0 ≤ ell) (hC : 0 ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huSq : u ^ 2 ≤ C * k ^ 2 / m) (hvSq : v ^ 2 ≤ C * ell ^ 2 / m) :
    u * v ≤ C * (k * ell / m) := by
  have hU : u ≤ Real.sqrt C * k / Real.sqrt m := by
    apply (sq_le_sq₀ hu (by positivity)).1
    simpa only [div_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hm.le] using huSq
  have hV : v ≤ Real.sqrt C * ell / Real.sqrt m := by
    apply (sq_le_sq₀ hv (by positivity)).1
    simpa only [div_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hm.le] using hvSq
  calc
    _ ≤ (Real.sqrt C * k / Real.sqrt m) * (Real.sqrt C * ell / Real.sqrt m) :=
      mul_le_mul hU hV hv (by positivity)
    _ = _ := by
      rw [div_mul_div_comm, ← pow_two (Real.sqrt m), Real.sq_sqrt hm.le]
      rw [show Real.sqrt C * k * (Real.sqrt C * ell) = Real.sqrt C ^ 2 * (k * ell) by ring,
        Real.sq_sqrt hC, mul_div_assoc]

/-- The final averaging angle estimate, with the exact coefficient and
the actual independent ordered-tuple intersection probabilities. -/
theorem angle_of_tuple_averages [Nonempty (K ↪ X)] [Nonempty (L ↪ X)]
    (v : (K ↪ X) → H) (u : (L ↪ X) → H) (hV : ∀ f, ‖v f‖ ≤ 1) (hU : ∀ g, ‖u g‖ ≤ 1)
    (c r : ℝ) (hm : 0 < (Fintype.card X : ℝ))
    (hSize : (Fintype.card K : ℝ) * Fintype.card L < Fintype.card X)
    (hGood : ∀ f g, ¬ overlap f g → ⟪v f, u g⟫_ℝ = r)
    (hVMean : ‖tupleAverage v‖ ^ 2 ≤
      (1 + 4 / c ^ 2) * (Fintype.card K : ℝ) ^ 2 / Fintype.card X)
    (hUMean : ‖tupleAverage u‖ ^ 2 ≤
      (1 + 4 / c ^ 2) * (Fintype.card L : ℝ) ^ 2 / Fintype.card X) :
    |r| ≤ (2 + 4 / c ^ 2) * ((Fintype.card K : ℝ) * Fintype.card L) /
      ((Fintype.card X : ℝ) - (Fintype.card K : ℝ) * Fintype.card L) := by
  let C := 1 + 4 / c ^ 2
  have hMul := norm_product_of_sq _ _ _ C _ _ hm (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by unfold C; positivity) (norm_nonneg _) (norm_nonneg _) hVMean hUMean
  have hCross := good_cross_bound (fun _ : K ↪ X => weight K X)
    (fun _ : L ↪ X => weight L X) v u overlap r (fun _ => weight_nonneg K X)
    (fun _ => weight_nonneg L X) (weight_sum K X) (weight_sum L X) hV hU hGood
  have hI := intersection_bound (K := K) (L := L) (X := X)
  rw [show (@overlap K L X) = (fun f g => ∃ a b, f a = g b) from rfl] at hCross
  have h := angle_of_average_bound _ _ _ C _ _ hm hSize (abs_nonneg r) hI
    (hCross.trans (add_le_add hMul le_rfl))
  simp only [C] at h
  convert h using 1; ring

/-- The manuscript's numerical constant with a conservative subtraction
of two coordinates for the intersecting span. -/
theorem numeric_angle (m k ell : ℝ) (hm : 10 ^ (12 : ℕ) - 2 ≤ m)
    (hk' : k ≤ 2) (hl : 0 ≤ ell) (hl' : ell ≤ 2) :
    (2 + 4 / (1 / 1000 : ℝ) ^ 2) * (k * ell) / (m - k * ell) ≤ 1 / 10000 := by
  have hb : k * ell ≤ (2 : ℝ) * 2 := mul_le_mul hk' hl' hl (by norm_num)
  have hpos : 0 < m - k * ell := by norm_num at hm hb; linarith
  apply (div_le_iff₀ hpos).2
  norm_num at hm hb ⊢
  linarith

end Papers.LowTotalDegree.BCSHalting.FixedSpanAngleAveraging
