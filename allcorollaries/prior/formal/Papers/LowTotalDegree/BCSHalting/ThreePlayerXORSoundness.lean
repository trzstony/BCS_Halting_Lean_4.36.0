module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORFolded
public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORDecoder
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-! The exact analytic soundness transfer of the normalized three-player
XOR test, with the paper's constant and fixed local questions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORSoundness

open Matrix QuantumParallelRepetition ComparisonOperatorCauchy Cslib.BitString
open ThreePlayerXORFourier ThreePlayerXORDecoder ThreePlayerXORFolded
open Finset hiding expect
open scoped ComplexOrder MatrixOrder Kronecker

variable {X Y A B n m k : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype n] [Fintype m] [Fintype k]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]


/-- Each squared noise factor is bounded by the corresponding reciprocal
level times r²/(1 - r²). -/
theorem level_mul_noise_sq_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (d : ℕ) :
    (d : ℝ) * q ^ d ≤ q / (1 - q) := by
  calc
    (d : ℝ) * q ^ d = ∑ _i ∈ Finset.range d, q ^ d := by simp
    _ ≤ ∑ i ∈ Finset.range d, q ^ (i + 1) :=
      Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one hq hq1.le (Finset.mem_range.mp hi)
    _ = q * (∑ i ∈ Finset.range d, q ^ i) := by simp only [pow_succ', Finset.mul_sum]
    _ ≤ q * (1 / (1 - q)) := by
      apply mul_le_mul_of_nonneg_left _ hq
      rw [le_div_iff₀ (sub_pos.mpr hq1), geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hq _)
    _ = q / (1 - q) := by ring

section GeometricBound

variable [DecidableEq n] [DecidableEq m] [DecidableEq k]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
open Classical in
private theorem local_squareMass_nonneg (ρ : DensityMatrix ((n × m) × k))
    (π : X → Y → A → B)
    (U : X → (A → Bool) → Matrix n n ℂ) (V : Y → (B → Bool) → Matrix m m ℂ)
    (x : X) (y : Y) (s : A → Bool) :
    0 ≤ squareMass ρ (fun e : X × Y => π e.1 e.2)
      (fun e => U e.1) (fun e => V e.2) (x, y) s := by
  unfold squareMass
  rw [← reduceRight_expect]
  exact trace_mul_posSemidef_nonneg (reduceRight ρ).positive
    ((Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg _)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg _)))

omit [DecidableEq X] [DecidableEq Y] in
/-- All constants in the manuscript's comparison between geometric Fourier
weight and the actual two-player decoder mass. -/
theorem weighted_squareMass_le_decodedMass (ρ : DensityMatrix ((n × m) × k))
    (G : Game X Y A B) (π : X → Y → A → B) (r : ℝ)
    (U : X → (A → Bool) → Matrix n n ℂ) (V : Y → (B → Bool) → Matrix m m ℂ)
    (hr : 0 ≤ r) (hr1 : r < 1) :
    (∑ x, ∑ y, G.questionWeight x y * ∑ s, (noiseFactor r s)^2 *
      squareMass ρ (fun e : X × Y => π e.1 e.2) (fun e => U e.1) (fun e => V e.2) (x, y) s) ≤
      (r ^ 2 / (1 - r ^ 2)) * decodedMass ρ G π U V := by
  unfold decodedMass
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun s _ => ?_
  let p := squareMass ρ (fun e : X × Y => π e.1 e.2) (fun e => U e.1) (fun e => V e.2) (x, y) s
  have hp : 0 ≤ p := local_squareMass_nonneg ρ π U V x y s
  rw [mul_left_comm (r ^ 2 / (1 - r ^ 2))]
  apply mul_le_mul_of_nonneg_left _ (G.weight_nonneg x y)
  by_cases hs : Odd (level s)
  · simp only [noiseFactor, ite_eq_left hs]
    change (r ^ level s)^2 * p ≤ r ^ 2 / (1 - r ^ 2) * (p / (level s : ℝ))
    have hpos : (0 : ℝ) < level s := by exact_mod_cast hs.pos
    have hq1 : r ^ 2 < 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)]
    have h := level_mul_noise_sq_le (r ^ 2) (sq_nonneg r) hq1 (level s)
    have hh : (r ^ level s)^2 ≤ (r ^ 2 / (1 - r ^ 2)) / level s := by
      rw [le_div_iff₀ hpos, mul_comm, ← pow_mul, mul_comm (level s) 2, pow_mul]
      exact h
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hh hp
      _ = _ := by ring
  · simp [noiseFactor, hs]


end GeometricBound

private theorem effective_contraction {d I : Type} [Fintype d] [DecidableEq d]
    (i₀ : I) (F : Rep i₀ → Matrix d d ℂ) (hF : ∀ f, star (F f) * F f ≤ 1)
    (f : I → Bool) : star (effective i₀ F f) * effective i₀ F f ≤ 1 := by
  unfold effective
  cases h : f i₀ <;> simpa [h] using hF (representative i₀ f)

private theorem effective_selfadjoint {d I : Type}
    (i₀ : I) (F : Rep i₀ → Matrix d d ℂ) (hF : ∀ f, IsSelfAdjoint (F f))
    (f : I → Bool) : IsSelfAdjoint (effective i₀ F f) := by
  unfold effective
  cases h : f i₀
  · simpa [h] using hF (representative i₀ f)
  · simpa [h] using (hF (representative i₀ f)).neg

open Classical in
/-- If the repeated projection game has entangled value at most (1 - r²)η²,
the normalized handwritten XOR test has absolute bias at most η. The first
and third players see only x and their strings; the second sees only y. -/
theorem normalized_projection_bias_le (ρ : DensityMatrix ((n × m) × k))
    (G : Game X Y A B) (π : X → Y → A → B)
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = π x y a)
    (a₀ : A) (b₀ : B) (r η : ℝ) (hr : 0 < r) (hr1 : r < 1) (hη : 0 ≤ η)
    (hgap : entangledValue G ≤ (1 - r ^ 2) * η ^ 2)
    (U : X → Rep a₀ → Matrix n n ℂ) (V : Y → Rep b₀ → Matrix m m ℂ)
    (W : X → Rep a₀ → Matrix k k ℂ)
    (hU : ∀ x f, star (U x f) * U x f ≤ 1)
    (hV : ∀ y f, star (V y f) * V y f ≤ 1)
    (hW : ∀ x f, star (W x f) * W x f ≤ 1)
    (hWherm : ∀ x f, IsSelfAdjoint (W x f)) :
    |normalizedBias ρ (fun e : X × Y => G.questionWeight e.1 e.2)
      (fun e => π e.1 e.2) a₀ b₀ r
        (fun e => U e.1) (fun e => V e.2) (fun e => W e.1)| ≤ η := by
  let ψ (e : X × Y) := G.questionWeight e.1 e.2
  let φ (e : X × Y) := π e.1 e.2
  let Z := normalization ψ φ a₀ b₀ r
  let β := normalizedBias ρ ψ φ a₀ b₀ r (fun e => U e.1) (fun e => V e.2) (fun e => W e.1)
  let DU := fun x => effective a₀ (U x)
  let DV := fun y => effective b₀ (V y)
  have hp : ∀ e, 0 ≤ ψ e := fun e => G.weight_nonneg e.1 e.2
  have hp1 : ∑ e, ψ e = 1 := by simpa only [Fintype.sum_prod_type, ψ] using G.weight_normalized
  have hZ : r ≤ Z := (normalization_bounds ψ φ a₀ b₀ r hp hp1 (by linarith) hr1.le).1
  have hZ0 := hr.trans_le hZ
  have hZ2 : 0 < Z ^ 2 := by positivity
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1.le)]
  have hB := normalizedBias_sq_le ρ ψ φ a₀ b₀ r (fun e => U e.1)
    (fun e => V e.2) (fun e => W e.1) hp hp1 hr hr1.le
    (fun e => effective_selfadjoint a₀ (W e.1) (hWherm e.1))
    (fun e => effective_contraction a₀ (W e.1) (hW e.1))
  change |β|^2 ≤ (∑ e, ψ e * ∑ s, (noiseFactor r s)^2 *
      squareMass ρ φ (fun e => DU e.1) (fun e => DV e.2) e s) / Z ^ 2 at hB
  rw [Fintype.sum_prod_type] at hB
  have hm := weighted_squareMass_le_decodedMass ρ G π r DU DV hr.le hr1
  have hd := decodedMass_le_entangledValue ρ G π hG a₀ b₀ DU DV
    (fun x => effective_contraction a₀ (U x) (hU x))
    (fun y => effective_contraction b₀ (V y) (hV y))
  have H := hB.trans (div_le_div_of_nonneg_right hm hZ2.le)
  have hD := mul_le_mul_of_nonneg_left (hd.trans hgap) (div_nonneg (sq_nonneg r) hr2.le)
  have hb : |β|^2 ≤ η ^ 2 := calc
    _ ≤ ((r ^ 2 / (1 - r ^ 2)) * ((1 - r ^ 2) * η ^ 2)) / Z ^ 2 := H.trans
      (div_le_div_of_nonneg_right hD hZ2.le)
    _ = (r ^ 2 * η ^ 2) / Z ^ 2 := by field_simp [hr2.ne', hZ0.ne']
    _ ≤ η ^ 2 := (div_le_iff₀ hZ2).2 (by
      have hsq := pow_le_pow_left₀ hr.le hZ 2
      simpa only [mul_comm (η ^ 2)] using mul_le_mul_of_nonneg_right hsq (sq_nonneg η))
  change |β| ≤ η
  nlinarith [abs_nonneg β]

#print axioms normalized_projection_bias_le

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORSoundness
