module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORSampler
public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORNormalize
import Mathlib.Tactic

/-! The actual folded sign-cube sampler, and its connection to the unbiased
pairing and three-player Fourier estimate. The joint displayed question
records the projected edge and the three representative strings. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORFolded

open Matrix QuantumParallelRepetition Cslib.BitString
open ThreePlayerXORNormalize ThreePlayerXORSampler ThreePlayerXORFourier
open Finset hiding expect
open scoped Kronecker ComplexOrder MatrixOrder

variable {A B E n m k : Type}
  [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [Fintype n] [Fintype m] [Fintype k]

/-- One representative per orbit under simultaneous sign reversal. -/
abbrev Rep {A : Type} (anchor : A) := {f : A → Bool // f anchor = false}

noncomputable instance repDecidableEq {I : Type} (anchor : I) : DecidableEq (Rep anchor) :=
  Classical.decEq _

/-- Flip all bits precisely when the anchor bit is true. -/
def representative (anchor : A) (f : A → Bool) : Rep anchor :=
  ⟨fun i => f i ^^ f anchor, by change (f anchor ^^ f anchor) = false; simp⟩

omit [Fintype A] [DecidableEq A] in
theorem representative_neg (anchor : A) (f : A → Bool) :
    representative anchor (f + fun _ => true) = representative anchor f := by
  apply Subtype.ext
  funext i
  change ((f i + true) ^^ (f anchor + true)) = (f i ^^ f anchor)
  cases f i <;> cases f anchor <;> rfl

omit [Fintype A] [DecidableEq A] in
theorem representative_sign (anchor i : A) (f : A → Bool) :
    signVal (f anchor) * signVal ((representative anchor f).val i) = signVal (f i) := by
  change signVal (f anchor) * signVal (f i ^^ f anchor) = signVal (f i)
  rw [signVal_xor, ← mul_left_comm, signVal_mul_self, mul_one]

/-- The sign multiplying a folded answer to obtain the original answer. -/
noncomputable def effective {R : Type*} [AddCommGroup R] [Module ℝ R] (anchor : A)
    (F : Rep anchor → R) (f : A → Bool) : R :=
  signVal (f anchor) • F (representative anchor f)

omit [Fintype A] [DecidableEq A] in
theorem effective_odd {R : Type*} [AddCommGroup R] [Module ℝ R] (anchor : A)
    (F : Rep anchor → R) (f : A → Bool) :
    effective anchor F (f + fun _ => true) = -effective anchor F f := by
  unfold effective
  rw [representative_neg]
  change signVal (f anchor + true) • _ = -(signVal (f anchor) • _)
  rw [Bool.add_eq_xor, signVal_xor, signVal_true, mul_neg, mul_one, neg_smul]

/-- A raw sample consists of the edge and independent strings f, g, and ξ. -/
abbrev Raw (E A B : Type) := E × (A → Bool) × (B → Bool) × (A → Bool)

/-- The three questions jointly reveal the edge and the three sent strings. -/
abbrev Displayed (E : Type) {A B : Type} (a₀ : A) (b₀ : B) :=
  E × Rep a₀ × Rep b₀ × Rep a₀

/-- In Boolean coordinates, multiplication of three strings is addition. -/
def third (π : E → A → B) (t : Raw E A B) : A → Bool :=
  t.2.1 + (fun a => t.2.2.1 (π t.1 a)) + t.2.2.2

def displayed (π : E → A → B) (a₀ : A) (b₀ : B) (t : Raw E A B) :
    Displayed E a₀ b₀ :=
  (t.1, representative a₀ t.2.1, representative b₀ t.2.2.1, representative a₀ (third π t))

/-- The product of signs discarded by folding, originally the test predicate. -/
noncomputable def discardedSign (π : E → A → B) (a₀ : A) (b₀ : B)
    (t : Raw E A B) : ℝ :=
  signVal (t.2.1 a₀) * signVal (t.2.2.1 b₀) * signVal (third π t a₀)

/-- Exact weight of the original independent sample. -/
noncomputable def originalWeight (p : E → ℝ) (r : ℝ) (t : Raw E A B) : ℝ :=
  p t.1 * (cubeNorm A * (cubeNorm B * noiseWeight r t.2.2.2))

noncomputable def normalization (p : E → ℝ) (π : E → A → B) (a₀ : A) (b₀ : B)
    (r : ℝ) : ℝ := totalAbs (displayed π a₀ b₀) (originalWeight p r) (discardedSign π a₀ b₀)


omit [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem originalWeight_nonneg (p : E → ℝ) (r : ℝ) (hp : ∀ e, 0 ≤ p e)
    (hr0 : -1 ≤ r) (hr1 : r ≤ 1) (t : Raw E A B) : 0 ≤ originalWeight p r t := by
  unfold originalWeight
  refine mul_nonneg (hp t.1) (mul_nonneg (by unfold cubeNorm; positivity) <|
    mul_nonneg (by unfold cubeNorm; positivity) ?_)
  unfold noiseWeight
  exact Finset.prod_nonneg fun a _ => by split <;> linarith

private theorem cubeNorm_mul_sum_const (I : Type) [Fintype I] [DecidableEq I] (c : ℝ) :
    cubeNorm I * (∑ _f : I → Bool, c) = c := by
  simp only [cubeNorm, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  rw [inv_mul_cancel₀ (by positivity), one_mul]

private theorem cubeNorm_cancel_double_const (c : ℝ) :
    cubeNorm A * (cubeNorm B * ∑ _f : A → Bool, ∑ _g : B → Bool, c) = c := by
  calc
    _ = cubeNorm A * ∑ _f : A → Bool, cubeNorm B * ∑ _g : B → Bool, c := by
      rw [← mul_sum]
    _ = _ := by simp only [cubeNorm_mul_sum_const]

private theorem noise_sum (r : ℝ) : ∑ z : A → Bool, noiseWeight r z = 1 := by
  classical
  have h := noiseWeight_walshSign_sum r (0 : A → Bool)
  have hlevel : level (0 : A → Bool) = 0 := by
    change level (fun _ : A => false) = 0
    simp [level]
  simpa [walshSign, zero_dotProduct, show (0 : Bool) = false from rfl, hlevel] using h

omit [DecidableEq E] in
theorem originalWeight_sum (p : E → ℝ) (r : ℝ) (hp : ∑ e, p e = 1) :
    ∑ t : Raw E A B, originalWeight p r t = 1 := by
  simp only [Fintype.sum_prod_type, originalWeight, ← mul_sum, noise_sum]
  simp only [cubeNorm_cancel_double_const, mul_one, hp]

/-- Single-coordinate noise moment. -/
theorem noise_coordinate_mean (r : ℝ) (a : A) :
    ∑ z : A → Bool, noiseWeight r z * signVal (z a) = r := by
  let s : A → Bool := fun i => decide (i = a)
  have hS : (univ.filter fun i => s i = true) = {a} := by ext i; simp [s]
  have hL : level s = 1 := by rw [level, hS, card_singleton]
  have hS' (z : A → Bool) : walshSign s z = signVal (z a) := by
    unfold walshSign dotProduct
    have h (i : A) : s i * z i = if i = a then z a else 0 := by
      by_cases hi : i = a <;> simp [s, hi, Bool.mul_eq_and, Bool.zero_eq_false]
    simp only [h]
    simp
  simpa only [hS', hL, pow_one] using noiseWeight_walshSign_sum r s

/-- The folded coordinate-reading witness used for the lower bound on Z.
The edge parameter is allowed here because only the norm is being bounded. -/
noncomputable def coordinateCorr (a : E → A) (π : E → A → B) {a₀ : A} {b₀ : B}
    (q : Displayed E a₀ b₀) : ℝ :=
  signVal (q.2.1.val (a q.1)) * signVal (q.2.2.1.val (π q.1 (a q.1))) *
    signVal (q.2.2.2.val (a q.1))

omit [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
private theorem coordinate_sign_cancels (π : E → A → B) (a : E → A) (t : Raw E A B) :
    signVal (t.2.1 (a t.1)) * signVal (t.2.2.1 (π t.1 (a t.1))) *
      signVal (third π t (a t.1)) = signVal (t.2.2.2 (a t.1)) := by
  let x := signVal (t.2.1 (a t.1))
  let y := signVal (t.2.2.1 (π t.1 (a t.1)))
  let z := signVal (t.2.2.2 (a t.1))
  change x * y * signVal ((t.2.1 (a t.1) + t.2.2.1 (π t.1 (a t.1))) +
    t.2.2.2 (a t.1)) = z
  simp only [Bool.add_eq_xor, signVal_xor]
  change x * y * (x * y * z) = z
  calc
    _ = (x*x) * (y*y) * z := by ring
    _ = z := by simp [x, y, signVal_mul_self]

omit [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem discarded_coordinate_eq_noise (π : E → A → B) (a : E → A)
    (a₀ : A) (b₀ : B) (t : Raw E A B) :
    discardedSign π a₀ b₀ t * coordinateCorr a π (displayed π a₀ b₀ t) =
      signVal (t.2.2.2 (a t.1)) := by
  rw [← coordinate_sign_cancels π a t]
  unfold discardedSign coordinateCorr displayed
  simp only
  rw [← representative_sign a₀ (a t.1) t.2.1,
    ← representative_sign b₀ (π t.1 (a t.1)) t.2.2.1,
    ← representative_sign a₀ (a t.1) (third π t)]
  ring

omit [DecidableEq E] in
theorem coordinate_raw_bias (p : E → ℝ) (π : E → A → B) (a : E → A)
    (a₀ : A) (b₀ : B) (r : ℝ) (hp : ∑ e, p e = 1) :
    ∑ t, originalWeight p r t * discardedSign π a₀ b₀ t *
      coordinateCorr a π (displayed π a₀ b₀ t) = r := by
  simp only [mul_assoc, discarded_coordinate_eq_noise, Fintype.sum_prod_type, originalWeight,
    ← mul_sum, noise_coordinate_mean, ← sum_mul, hp, one_mul]
  exact cubeNorm_cancel_double_const r

/-- The exact manuscript interval, certified by reading one coordinate on
each edge and by the original sample's total probability. -/
theorem normalization_bounds (p : E → ℝ) (π : E → A → B) (a₀ : A) (b₀ : B)
    (r : ℝ) (hp : ∀ e, 0 ≤ p e) (hp1 : ∑ e, p e = 1) (hr0 : -1 ≤ r) (hr1 : r ≤ 1) :
    r ≤ normalization p π a₀ b₀ r ∧ normalization p π a₀ b₀ r ≤ 1 := by
  constructor
  · exact (coordinate_raw_bias p π (fun _ => a₀) a₀ b₀ r hp1).symm.le.trans <|
      rawBias_le_totalAbs (displayed π a₀ b₀) (originalWeight p r) (discardedSign π a₀ b₀)
        (coordinateCorr (fun _ => a₀) π) (fun q => by
          simp [coordinateCorr, abs_mul])
  · exact (totalAbs_le_weight_sum (displayed π a₀ b₀) (originalWeight p r)
      (discardedSign π a₀ b₀) (originalWeight_nonneg p r hp hr0 hr1)
      (fun t => by simp [discardedSign, abs_mul])).trans
        (originalWeight_sum (A := A) (B := B) p r hp1).le

#print axioms normalization_bounds

/-- The normalized folded game has honest coordinate bias r/Z. For a
satisfying labeling, the selected coordinates depend only on local questions. -/
theorem coordinate_normalized_bias (p : E → ℝ) (π : E → A → B) (a : E → A)
    (a₀ : A) (b₀ : B) (r : ℝ) (hp : ∑ e, p e = 1) :
    (∑ q, foldedWeight (displayed π a₀ b₀) (originalWeight p r) (discardedSign π a₀ b₀) q *
      foldedSign (displayed π a₀ b₀) (originalWeight p r) (discardedSign π a₀ b₀) q *
        coordinateCorr a π q) = r / normalization p π a₀ b₀ r := by
  rw [foldedBias_eq_div, coordinate_raw_bias _ _ _ _ _ _ hp]
  rfl

private theorem expect_smul_real {d : Type} [Fintype d] (ρ : DensityMatrix d)
    (a : ℝ) (M : Matrix d d ℂ) :
    ComparisonOperatorCauchy.expect ρ (a • M) =
      a * ComparisonOperatorCauchy.expect ρ M := by
  simp only [ComparisonOperatorCauchy.expect, Matrix.mul_smul, Matrix.trace_smul]
  exact Complex.re_ofReal_mul _ _

/-- Expected product of the three local outcomes on the displayed strings. -/
noncomputable def displayedCorrelation (ρ : DensityMatrix ((n × m) × k))
    {a₀ : A} {b₀ : B}
    (U : E → Rep a₀ → Matrix n n ℂ) (V : E → Rep b₀ → Matrix m m ℂ)
    (W : E → Rep a₀ → Matrix k k ℂ) (q : Displayed E a₀ b₀) : ℝ :=
  ComparisonOperatorCauchy.expect ρ ((U q.1 q.2.1 ⊗ₖ V q.1 q.2.2.1) ⊗ₖ W q.1 q.2.2.2)

/-- The normalized signed game applied to the displayed correlation. -/
noncomputable def normalizedBias (ρ : DensityMatrix ((n × m) × k))
    (p : E → ℝ) (π : E → A → B) (a₀ : A) (b₀ : B) (r : ℝ)
    (U : E → Rep a₀ → Matrix n n ℂ) (V : E → Rep b₀ → Matrix m m ℂ)
    (W : E → Rep a₀ → Matrix k k ℂ) : ℝ :=
  ∑ q, foldedWeight (displayed π a₀ b₀) (originalWeight p r) (discardedSign π a₀ b₀) q *
    foldedSign (displayed π a₀ b₀) (originalWeight p r) (discardedSign π a₀ b₀) q *
    displayedCorrelation ρ U V W q

/-- Coalescing and normalizing the folded question law gives the concrete raw
test bias divided by Z, on the unchanged density matrix. -/
theorem normalizedBias_eq_raw (ρ : DensityMatrix ((n × m) × k))
    (p : E → ℝ) (π : E → A → B) (a₀ : A) (b₀ : B) (r : ℝ)
    (U : E → Rep a₀ → Matrix n n ℂ) (V : E → Rep b₀ → Matrix m m ℂ)
    (W : E → Rep a₀ → Matrix k k ℂ) :
    normalizedBias ρ p π a₀ b₀ r U V W =
      (∑ e, p e * rawEdgeBias ρ (π e) r (effective a₀ (U e))
        (effective b₀ (V e)) (effective a₀ (W e))) / normalization p π a₀ b₀ r := by
  unfold normalizedBias
  rw [foldedBias_eq_div]
  unfold normalization
  congr 1
  have h (t : Raw E A B) :
      discardedSign π a₀ b₀ t * displayedCorrelation ρ U V W (displayed π a₀ b₀ t) =
        ComparisonOperatorCauchy.expect ρ
          ((effective a₀ (U t.1) t.2.1 ⊗ₖ effective b₀ (V t.1) t.2.2.1) ⊗ₖ
            effective a₀ (W t.1) (third π t)) := by
    simp only [discardedSign, displayedCorrelation, displayed, effective, Matrix.smul_kronecker,
      Matrix.kronecker_smul, expect_smul_real]
    ring
  simp only [mul_assoc, h, Fintype.sum_prod_type, originalWeight, rawEdgeBias, Finset.mul_sum,
    third]

open Classical in
/-- The normalized displayed game inherits the exact original-state squared
Fourier mass bound, with the factor 1/Z² and no other loss. -/
theorem normalizedBias_sq_le (ρ : DensityMatrix ((n × m) × k))
    (p : E → ℝ) (π : E → A → B) (a₀ : A) (b₀ : B) (r : ℝ)
    (U : E → Rep a₀ → Matrix n n ℂ) (V : E → Rep b₀ → Matrix m m ℂ)
    (W : E → Rep a₀ → Matrix k k ℂ)
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∑ e, p e = 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hherm : ∀ e f, IsSelfAdjoint (effective a₀ (W e) f))
    (hW : ∀ e f, star (effective a₀ (W e) f) * effective a₀ (W e) f ≤ 1) :
    |normalizedBias ρ p π a₀ b₀ r U V W| ^ 2 ≤
      (∑ e, p e * ∑ s, (noiseFactor r s)^2 *
        squareMass ρ π (fun e => effective a₀ (U e)) (fun e => effective b₀ (V e)) e s) /
      (normalization p π a₀ b₀ r)^2 := by
  have hZ : 0 < normalization p π a₀ b₀ r :=
    hr.trans_le (normalization_bounds p π a₀ b₀ r hp hp1 (by linarith) hr1).1
  rw [normalizedBias_eq_raw, abs_div, abs_of_pos hZ, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact rawBias_sq_le ρ p π r (fun e => effective a₀ (U e))
    (fun e => effective b₀ (V e)) (fun e => effective a₀ (W e))
    hp hp1 (fun e => effective_odd a₀ (W e)) hherm hW

#print axioms coordinate_normalized_bias
#print axioms normalizedBias_eq_raw
#print axioms normalizedBias_sq_le


end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORFolded
