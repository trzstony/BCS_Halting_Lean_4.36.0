module
public import Papers.LowTotalDegree.BCSHalting.CornerWordLocalEnvelope
public import Papers.LowTotalDegree.BCSHalting.FilteredComponentChoice
public import Papers.LowTotalDegree.BCSHalting.TracialUnitaryQuotient
import Mathlib.Tactic

/-! A single detecting, nonexceptional block has vanishing error for
the entire growing set of short tested relations, jointly with any
other nonnegative cost that has vanishing rank-weighted mean. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CornerWordFiltered
open Matrix Filter Finset CornerWordTransport SlofstraSixRows UniformWordProjections
open PolarCornerBothSides CornerBasisTransfer CornerWordLocalEnvelope
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder
variable (l : Filter ℕ) (N : ℕ → ℕ) (Y A R : ℕ → Type)
  [∀ i, Nonempty (Fin (N i))] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [∀ i, Fintype (R i)]
local notation "M" i => Matrix (Fin (N i)) (Fin (N i)) ℂ

theorem exists_detecting_polar_words
    (q : (i : ℕ) → Y i → M i) (hq : ∀ i, Partition (q i)) (hn : ∀ i y, q i y ≠ 0)
    (U : (i : ℕ) → A i → _root_.unitary (M i)) (u v : (i : ℕ) → R i → List (A i))
    (b : (i : ℕ) → Y i → ℝ) (hb : ∀ i y, 0 ≤ b i y)
    (hc : ∀ i y a, ‖(U i a : M i) * q i y - q i y * (U i a : M i)‖ ≤ b i y)
    (len : ℕ) (hlen : ∀ i r, (u i r).length + (v i r).length ≤ len)
    (d other : (i : ℕ) → Y i → ℝ) (hd : ∀ i y, d i y ≤ 4)
    (ho : ∀ i y, 0 ≤ other i y) (ex : (i : ℕ) → Finset (Y i))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ l (𝓝 0))
    (hdet : ∀ᶠ i in l, 1 / 4 - ζ i ≤ ∑ y, mass (q i y) * d i y)
    (hEx : Tendsto (fun i => WeightedCutGreedy.mass (fun y => mass (q i y)) (ex i)) l (𝓝 0))
    (hmean : Tendsto (fun i => ∑ y, mass (q i y) * other i y) l (𝓝 0))
    (hB : Tendsto (fun i => (∑ y, b i y ^ 2) / (N i : ℝ)) l (𝓝 0))
    (hR : Tendsto (fun i =>
      (∑ r, ‖((u i r |>.map (U i)).prod : M i) - ((v i r |>.map (U i)).prod : M i)‖ ^ 2) /
        (N i : ℝ)) l (𝓝 0)) :
    ∃ (y : (i : ℕ) → Y i) (B : ∀ i, CornerCoordinates (q i (y i)))
      (V : ∀ i, A i → CornerUnitary (q i (y i))) (e : ℕ → ℝ),
      (∀ᶠ i in l, y i ∉ ex i ∧ 1 / 8 ≤ d i (y i)) ∧
      Tendsto (fun i => other i (y i)) l (𝓝 0) ∧ Tendsto e l (𝓝 0) ∧
      (∀ i a, ‖(U i a : M i) * q i (y i) - (V i a).val‖ ≤ b i (y i)) ∧
      ∀ i r, hsDistance ((u i r |>.map (fun a => cornerUnitary (B i) (V i a))).prod)
        ((v i r |>.map (fun a => cornerUnitary (B i) (V i a))).prod) ≤ e i := by
  classical
  have hpolar (i : ℕ) (y : Y i) (a : A i) :=
    exists_both_errors (U i a) (q i y) ((hq i).pos y).isHermitian ((hq i).idem y)
  choose V hV hVl using hpolar
  have hV' (i : ℕ) (y : Y i) (a : A i) :
      ‖(U i a : M i) * q i y - (V i y a).val‖ ≤ b i y := by
    nlinarith only [hV i y a, hc i y a, hb i y,
      norm_nonneg ((U i a : M i) * q i y - (V i y a).val),
      norm_nonneg ((U i a : M i) * q i y - q i y * (U i a : M i))]
  have hstage (i : ℕ) :=
    exists_normalized_envelope (hq i) (hn i) (U i) (V i) (u i) (v i) (b i) (hb i)
      (hV' i) len (hlen i)
  choose B η hη hstep hsum using hstage
  have ht : Tendsto (fun i => ∑ y, mass (q i y) * η i y) l (𝓝 0) := by
    have h := (hB.const_mul (2 * (len : ℝ) ^ 2)).add (hR.const_mul 2)
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards with i
    rw [hsum, Fintype.card_fin, add_div, mul_div_assoc, mul_div_assoc]
  have hm (i : ℕ) : (∑ y, mass (q i y)) = 1 := by
    unfold mass
    rw [← sum_div, ← Complex.re_sum, ← Matrix.trace_sum, (hq i).sum_eq, Matrix.trace_one]
    have hn0 : N i ≠ 0 := by
      simpa only [Fintype.card_fin] using (Fintype.card_ne_zero : Fintype.card (Fin (N i)) ≠ 0)
    simp [hn0]
  have htotal : Tendsto (fun i => ∑ y, mass (q i y) * (η i y + other i y)) l (𝓝 0) := by
    simpa only [mul_add, sum_add_distrib, add_zero] using ht.add hmean
  obtain ⟨chosen, hchosen, hcost⟩ := FilteredComponentChoice.choose_component l Y
    (fun i y => mass (q i y)) d (fun i y => η i y + other i y) ex
    (fun i y => (mass_pos ((hq i).pos y).isHermitian ((hq i).idem y) (hn i y)).le)
    hm hd (fun i y => add_nonneg (hη i y) (ho i y)) ζ hζ hdet hEx htotal
  have ha : Tendsto (fun i => η i (chosen i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcost
      (fun i => hη i (chosen i)) (fun i => le_add_of_nonneg_right (ho i (chosen i)))
  have hb' : Tendsto (fun i => other i (chosen i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcost
      (fun i => ho i (chosen i)) (fun i => le_add_of_nonneg_left (hη i (chosen i)))
  refine ⟨chosen, fun i => B i (chosen i), fun i => V i (chosen i),
    fun i => Real.sqrt (η i (chosen i)), hchosen, hb', ?_, fun i => hV' i (chosen i), ?_⟩
  · simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp ha)
  · intro i r
    exact (Real.le_sqrt (TracialUnitaryQuotient.distance_nonneg _ _) (hη i (chosen i))).2
      (hstep i (chosen i) r)

end Papers.LowTotalDegree.BCSHalting.CornerWordFiltered
