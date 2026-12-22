module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseMetric
public import Papers.LowTotalDegree.BCSHalting.CVYBaseWords
public import Papers.LowTotalDegree.BCSHalting.SlofstraSixRows
import Mathlib.Tactic

/-! Quantitative same-space extension along the actual prefix and split
equations. This isolates the matrix estimates used by the averaging proof. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset CVYFullWordWalk SlofstraSixRows
open scoped BigOperators Matrix.Norms.Frobenius

variable {D : Type} [Fintype D] [DecidableEq D]
variable {k : ℕ}

local notation "Mat" => Matrix D D ℂ

def hsLength (X : Mat) : ℝ := ‖X‖ / Real.sqrt (Fintype.card D)

theorem hsLength_nonneg (X : Mat) : 0 ≤ hsLength X := by
  unfold hsLength
  positivity

theorem hsLength_sq (X : Mat) : hsLength X ^ 2 = hsSq X := by
  unfold hsLength hsSq
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem hsLength_triangle (X Y : Mat) : hsLength (X + Y) ≤ hsLength X + hsLength Y := by
  unfold hsLength
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le X Y) (Real.sqrt_nonneg _)

theorem hsLength_left (U : unitary Mat) (X : Mat) : hsLength ((U : Mat) * X) = hsLength X := by
  simp only [hsLength, frobenius_unitary_mul U]

theorem hsLength_right (U : unitary Mat) (X : Mat) : hsLength (X * (U : Mat)) = hsLength X := by
  simp only [hsLength, frobenius_mul_unitary U]

theorem hsLength_sub_rev (X Y : Mat) : hsLength (X - Y) = hsLength (Y - X) := by
  simp only [hsLength, norm_sub_rev]

theorem hsLength_triangle_sub (A B C : Mat) :
    hsLength (A - C) ≤ hsLength (A - B) + hsLength (B - C) := by
  convert hsLength_triangle (A - B) (B - C) using 2
  abel

/-- The exact evaluation of the short addition word on arbitrary input
unitaries, with zero again evaluating to the identity. -/
theorem hsLength_additionWord (U : Binary k → unitary Mat) (h0 : U 0 = 1) (a b c : Binary k) :
    hsLength ((eval U (additionWord a b c)).val - 1) =
      hsLength ((U a : Mat) * (U b : Mat) - (U c : Mat)) := by
  have hword : eval U (additionWord a b c) = U a * U b * (U c)⁻¹ := by
    simp only [additionWord, eval_append, vectorLetter_sound _ h0, Bool.false_eq_true,
      ite_false, ite_true, mul_assoc]
  rw [hword]
  simp only [Submonoid.coe_mul]
  let X : Mat := (U a : Mat) * (U b : Mat) * ((U c)⁻¹).val - 1
  have hu : (((U c)⁻¹).val * (U c : Mat)) = 1 :=
    Unitary.star_mul_self_of_mem (U c).property
  have hmat : X * (U c : Mat) = (U a : Mat) * (U b : Mat) - (U c : Mat) := by
    dsimp only [X]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc ((U a : Mat) * (U b : Mat)),
      hu, Matrix.mul_one]
  exact (hsLength_right (U c) X).symm.trans (congrArg hsLength hmat)

def generatorDistance (U : Binary k → unitary Mat)
    (π : Multiplicative (Binary k) →* unitary Mat) (a : Binary k) : ℝ :=
  hsLength ((U a : Mat) - (π (label k a) : Mat))

theorem generatorDistance_add (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (π : Multiplicative (Binary k) →* unitary Mat) (a b : Binary k) :
    generatorDistance U π (a + b) ≤
      generatorDistance U π a + generatorDistance U π b +
        hsLength ((eval U (additionWord a b (a + b))).val - 1) := by
  have hmul :
      hsLength ((U a : Mat) * (U b : Mat) - ((π (label k (a + b)) : unitary Mat) : Mat)) ≤
        generatorDistance U π a + generatorDistance U π b := by
    have hm : label k (a + b) = label k a * label k b := rfl
    rw [hm, map_mul]
    change hsLength ((U a : Mat) * (U b : Mat) -
      (π (label k a) : Mat) * (π (label k b) : Mat)) ≤ _
    have hf : (U a : Mat) * (U b : Mat) - (π (label k a) : Mat) * (π (label k b) : Mat) =
        ((U a : Mat) - (π (label k a) : Mat)) * (U b : Mat) +
        (π (label k a) : Mat) * ((U b : Mat) - (π (label k b) : Mat)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hf]
    exact (hsLength_triangle _ _).trans_eq
      (by rw [hsLength_right, hsLength_left]; rfl)
  unfold generatorDistance at hmul ⊢
  rw [hsLength_additionWord _ h0]
  have ht := hsLength_triangle_sub (U (a + b) : Mat) ((U a : Mat) * (U b : Mat))
    (π (label k (a + b)) : Mat)
  rw [hsLength_sub_rev (U (a + b) : Mat) ((U a : Mat) * (U b : Mat))] at ht
  linarith

theorem generatorDistance_zero (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (π : Multiplicative (Binary k) →* unitary Mat) : generatorDistance U π 0 = 0 := by
  have hlabel : label k 0 = 1 := rfl
  rw [generatorDistance, h0, hlabel, map_one]
  change hsLength ((1 : Mat) - 1) = 0
  simp only [sub_self, hsLength, norm_zero, zero_div]

/-- Prefix telescoping in normalized distance before squaring: at most
one basis error and one relator error per nonzero addition. -/
theorem prefix_distance_bound (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (π : Multiplicative (Binary k) →* unitary Mat) (v : Binary k)
    (e b : ℝ) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hrel : ∀ i ∈ support v, hsLength ((eval U (prefixWord v i)).val - 1) ≤ e)
    (hbasis : ∀ i, generatorDistance U π (standard i) ≤ b) (r : ℕ) (hr : r ≤ k) :
    generatorDistance U π (prefixVector v r) ≤ r * (b + e) := by
  induction r with
  | zero =>
    simp only [prefix_zero, generatorDistance_zero U h0 π, Nat.cast_zero, zero_mul, le_refl]
  | succ r ih =>
    let i : Fin k := ⟨r, lt_of_lt_of_le (Nat.lt_succ_self r) hr⟩
    have hi : i.val = r := rfl
    have happ := ih (Nat.le_of_succ_le hr)
    by_cases h : i ∈ support v
    · have hs := prefix_step_nonzero v i h
      have hstep := generatorDistance_add U h0 π (prefixVector v r) (standard i)
      rw [show prefixVector v r + standard i = prefixVector v (r + 1) from hs.symm] at hstep
      have hl : additionWord (prefixVector v r) (standard i) (prefixVector v (r + 1)) =
          prefixWord v i := rfl
      rw [hl] at hstep
      rw [Nat.cast_succ]
      linarith [hbasis i, hrel i h]
    · have hz : v i = 0 := by simpa only [mem_support, not_not] using h
      have hs := prefix_step v i
      rw [hi, hz, zero_smul, add_zero] at hs
      rw [hs, Nat.cast_succ]
      linarith

/-- One split costs at most three times the sum of its three squared
errors, before any use of the exact split marginals. -/
theorem split_error_bound (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (π : Multiplicative (Binary k) →* unitary Mat) (v : Binary k) (i : Fin k) :
    (generatorDistance U π v) ^ 2 ≤
      3 * ((generatorDistance U π (standard i)) ^ 2 +
        (generatorDistance U π (v + standard i)) ^ 2 +
        hsSq ((eval U (splitWord v i)).val - 1)) := by
  have hv : standard i + (v + standard i) = v := by
    rw [← add_assoc, add_comm (standard i) v, add_assoc, vector_add_self, add_zero]
  have hl := generatorDistance_add U h0 π (standard i) (v + standard i)
  rw [hv] at hl
  change _ ≤ _ + _ + hsLength ((eval U (splitWord v i)).val - 1) at hl
  rw [← hsLength_sq]
  have ho : 0 ≤ generatorDistance U π v := hsLength_nonneg _
  have hh := pow_le_pow_left₀ ho hl 2
  nlinarith [sq_nonneg (generatorDistance U π (standard i) -
      generatorDistance U π (v + standard i)),
    sq_nonneg (generatorDistance U π (standard i) -
      hsLength ((eval U (splitWord v i)).val - 1)),
    sq_nonneg (generatorDistance U π (v + standard i) -
      hsLength ((eval U (splitWord v i)).val - 1))]

end Papers.LowTotalDegree.BCSHalting.CVYBase
