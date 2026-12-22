module

public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantTrace
import Mathlib.Tactic

/-! Exact finite realization of the reversible walk on complex
functions and its passage through the actual weighted null quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Finset
open scoped BigOperators Topology

section FiniteWalk

variable {Y : Type} [Fintype Y]

def transition (μ : Y → ℝ) (w : Y → Y → ℝ) (x y : Y) : ℝ := w x y / μ x

def rowAverage (μ : Y → ℝ) (w : Y → Y → ℝ) (f : Y → ℂ) (x : Y) : ℂ :=
  weightedTrace (transition μ w x) f

theorem transition_sum (μ : Y → ℝ) (w : Y → Y → ℝ)
    (hμ : ∀ x, 0 < μ x) (hr : ∀ x, ∑ y, w x y = μ x) (x : Y) :
    ∑ y, transition μ w x y = 1 := by
  simp only [transition, ← sum_div, hr, div_self (hμ x).ne']

omit [Fintype Y] in
theorem transition_nonneg (μ : Y → ℝ) (w : Y → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hw : ∀ x y, 0 ≤ w x y) (x y : Y) :
    0 ≤ transition μ w x y := div_nonneg (hw x y) (hμ x)

theorem rowAverage_sub (μ : Y → ℝ) (w : Y → Y → ℝ) (f g : Y → ℂ) :
    rowAverage μ w (f - g) = rowAverage μ w f - rowAverage μ w g :=
  funext fun x => weightedTrace_sub (transition μ w x) _ _

theorem weightedTrace_const (p : Y → ℝ) (hp : ∑ x, p x = 1) (a : ℂ) :
    weightedTrace p (fun _ => a) = a := by
  unfold weightedTrace
  rw [← sum_mul, ← Complex.ofReal_sum, hp, Complex.ofReal_one, one_mul]

theorem weightedTrace_sq_le (p : Y → ℝ) (f : Y → ℂ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) : ‖weightedTrace p f‖ ^ 2 ≤ massSq p f := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (weightedTrace_norm_le p f hp hs) 2
  rwa [Real.sq_sqrt (massSq_nonneg _ _ hp)] at h

theorem rowAverage_bound (μ : Y → ℝ) (w : Y → Y → ℝ) (f : Y → ℂ)
    (hμ : ∀ x, 0 < μ x) (hw : ∀ x y, 0 ≤ w x y) (hr : ∀ x, ∑ y, w x y = μ x)
    (K : ℝ) (hK : ∀ x, ‖f x‖ ≤ K) (x : Y) :
    ‖rowAverage μ w f x‖ ≤ K := by
  unfold rowAverage weightedTrace
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y, transition μ w x y * K := by
      refine sum_le_sum fun y _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (transition_nonneg μ w (fun z => (hμ z).le) hw x y)]
      exact mul_le_mul_of_nonneg_left (hK y)
        (transition_nonneg μ w (fun z => (hμ z).le) hw x y)
    _ = K := by rw [← sum_mul, transition_sum μ w hμ hr, one_mul]

theorem sum_transition_mul (μ : Y → ℝ) (w : Y → Y → ℝ) (g : Y → Y → ℝ)
    (hμ : ∀ x, 0 < μ x) :
    (∑ x, μ x * ∑ y, transition μ w x y * g x y) = ∑ x, ∑ y, w x y * g x y := by
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [transition, ← mul_assoc, mul_div_cancel₀ _ (hμ x).ne']

theorem rowAverage_l2_contraction (μ : Y → ℝ) (w : Y → Y → ℝ) (f : Y → ℂ)
    (hμ : ∀ x, 0 < μ x) (hw : ∀ x y, 0 ≤ w x y) (hr : ∀ x, ∑ y, w x y = μ x)
    (hSymm : ∀ x y, w x y = w y x) :
    massSq μ (rowAverage μ w f) ≤ massSq μ f := by
  calc
    _ ≤ ∑ x, μ x * ∑ y, transition μ w x y * ‖f y‖ ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      exact mul_le_mul_of_nonneg_left
        (weightedTrace_sq_le _ f (transition_nonneg μ w (fun z => (hμ z).le) hw x)
          (transition_sum μ w hμ hr x)) (hμ x).le
    _ = ∑ x, ∑ y, w x y * ‖f y‖ ^ 2 := sum_transition_mul μ w (fun _ y => ‖f y‖ ^ 2) hμ
    _ = _ := by rw [sum_comm]; simp only [← hSymm, ← sum_mul, hr, massSq]

/-- Control of the fixed-point defect by the exact Dirichlet form. -/
theorem defect_l2_le_energy (μ : Y → ℝ) (w : Y → Y → ℝ) (f : Y → ℂ)
    (hμ : ∀ x, 0 < μ x) (hw : ∀ x y, 0 ≤ w x y) (hr : ∀ x, ∑ y, w x y = μ x) :
    massSq μ (f - rowAverage μ w f) ≤ 2 * dirichletSq w f := by
  have hpoint (x : Y) :
      f x - rowAverage μ w f x = weightedTrace (transition μ w x) (fun y => f x - f y) := by
    change _ = weightedTrace (transition μ w x) ((fun _ => f x) - f)
    rw [weightedTrace_sub, weightedTrace_const _ (transition_sum μ w hμ hr x)]
    rfl
  calc
    _ ≤ ∑ x, μ x * ∑ y, transition μ w x y * ‖f x - f y‖ ^ 2 := by
      refine sum_le_sum fun x _ => ?_
      change μ x * ‖f x - rowAverage μ w f x‖ ^ 2 ≤ _
      rw [hpoint]
      exact mul_le_mul_of_nonneg_left
        (weightedTrace_sq_le _ _ (transition_nonneg μ w (fun z => (hμ z).le) hw x)
          (transition_sum μ w hμ hr x)) (hμ x).le
    _ = ∑ x, ∑ y, w x y * ‖f x - f y‖ ^ 2 :=
      sum_transition_mul μ w (fun x y => ‖f x - f y‖ ^ 2) hμ
    _ = _ := by unfold dirichletSq; ring

private theorem norm_sub_sq_eq (z t : ℂ) :
    ‖z - t‖ ^ 2 = ‖z‖ ^ 2 + ‖t‖ ^ 2 - 2 * (star z * t).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem dirichletSq_trace (μ : Y → ℝ) (w : Y → Y → ℝ) (f : Y → ℂ)
    (hμ : ∀ x, 0 < μ x) (hr : ∀ x, ∑ y, w x y = μ x)
    (hSymm : ∀ x y, w x y = w y x) :
    dirichletSq w f = (weightedTrace μ (star f * (f - rowAverage μ w f))).re := by
  let c := fun x y => (star (f x) * f y).re
  have hL : (∑ x, ∑ y, w x y * ‖f x‖ ^ 2) = massSq μ f := by
    simp only [massSq, ← sum_mul, hr]
  have hR : (∑ x, ∑ y, w x y * ‖f y‖ ^ 2) = massSq μ f := by
    rw [sum_comm]
    simp only [← hSymm, ← sum_mul, hr, massSq]
  have hCross : (weightedTrace μ (star f * rowAverage μ w f)).re =
      ∑ x, ∑ y, w x y * c x y := by
    rw [weightedTrace, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    change ((μ x : ℂ) * (star (f x) * (∑ y, (transition μ w x y : ℂ) * f y))).re = _
    rw [mul_sum, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    have he : (μ x : ℂ) * (star (f x) * ((transition μ w x y : ℂ) * f y)) =
        (w x y : ℂ) * (star (f x) * f y) := by
      rw [transition, Complex.ofReal_div]
      have hN : (μ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ x).ne'
      field_simp
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_sub, weightedTrace_sub, Complex.sub_re, weightedTrace_gram, hCross]
  unfold dirichletSq
  simp_rw [norm_sub_sq_eq, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [hL, hR]
  have hCoeff : (∑ x, ∑ y, w x y * (2 * (star (f x) * f y).re)) =
      2 * ∑ x, ∑ y, w x y * c x y := by
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by dsimp [c]; ring
  rw [hCoeff]
  ring

/-- The reverse implication uses a uniform operator-norm bound on the
test function, as in the bounded-sequence model of the tracial limit. -/
theorem energy_le_bounded_defect (μ : Y → ℝ) (w : Y → Y → ℝ) (f : Y → ℂ)
    (hμ : ∀ x, 0 < μ x) (hr : ∀ x, ∑ y, w x y = μ x)
    (hSymm : ∀ x y, w x y = w y x) (hSum : ∑ x, μ x = 1)
    (K : ℝ) (hK : ∀ x, ‖f x‖ ≤ K) :
    dirichletSq w f ≤ Real.sqrt (K ^ 2 * massSq μ (f - rowAverage μ w f)) := by
  rw [dirichletSq_trace μ w f hμ hr hSymm]
  exact (Complex.re_le_norm _).trans ((weightedTrace_norm_le _ _ (fun x => (hμ x).le) hSum).trans
    (Real.sqrt_le_sqrt (massSq_mul_le_left _ _ _ (fun x => (hμ x).le) K (fun x => by
      change ‖star (f x)‖ ≤ K
      rw [norm_star]
      exact hK x))))

end FiniteWalk

section Sequences

variable {X : ℕ → Type} [∀ i, Fintype (X i)]
variable (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
variable (hPos : ∀ i x, 0 < μ i x)

def walkSeq (f : BoundedSeq X) : BoundedSeq X :=
  ⟨fun i => rowAverage (μ i) (w i) (f.val i),
    by
      obtain ⟨K, hK⟩ := f.property
      exact ⟨K, fun i => rowAverage_bound (μ i) (w i) (f.val i) (hPos i)
        (hW.edge_nonneg i) (hW.row_sum i) K (hK i)⟩⟩

theorem walkSeq_sub (f g : BoundedSeq X) :
    walkSeq μ w hW hPos (f - g) = walkSeq μ w hW hPos f - walkSeq μ w hW hPos g :=
  Subtype.ext (funext fun i => rowAverage_sub (μ i) (w i) (f.val i) (g.val i))

theorem walkSeq_preserves_null {l : Filter ℕ} {f : BoundedSeq X} (hf : L2Null μ l f) :
    L2Null μ l (walkSeq μ w hW hPos f) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
  · exact fun i => massSq_nonneg (μ i) _ (hW.mass_nonneg i)
  · exact fun i => rowAverage_l2_contraction (μ i) (w i) (f.val i) (hPos i)
      (hW.edge_nonneg i) (hW.row_sum i) (hW.symmetric i)

variable (l : Filter ℕ)

/-- The actual Markov walk descends to the weighted L² quotient. -/
def quotientWalk : Quot μ hW.mass_nonneg l → Quot μ hW.mass_nonneg l :=
  Quotient.lift (fun f : BoundedSeq X => mkClass μ hW.mass_nonneg l (walkSeq μ w hW hPos f)) (by
    intro f g h
    apply (mkClass_eq_iff μ hW.mass_nonneg l _ _).2
    rw [← walkSeq_sub μ w hW hPos]
    exact walkSeq_preserves_null μ w hW hPos ((Submodule.quotientRel_def _).1 h))

theorem quotientWalk_mk (f : BoundedSeq X) :
    quotientWalk μ w hW hPos l (mkClass μ hW.mass_nonneg l f) =
      mkClass μ hW.mass_nonneg l (walkSeq μ w hW hPos f) := rfl

theorem energyNull_iff_walk_defect (hSum : ∀ i, ∑ x, μ i x = 1) (f : BoundedSeq X) :
    EnergyNull w l f ↔ L2Null μ l (f - walkSeq μ w hW hPos f) := by
  constructor
  · intro he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun i => 2 * dirichletSq (w i) (f.val i)) l (𝓝 0) by
        simpa only [mul_zero] using he.const_mul 2)
    · exact fun i => massSq_nonneg (μ i) _ (hW.mass_nonneg i)
    · exact fun i => defect_l2_le_energy (μ i) (w i) (f.val i) (hPos i)
        (hW.edge_nonneg i) (hW.row_sum i)
  · intro hD
    obtain ⟨K, hK⟩ := f.property
    have hS : Tendsto (fun i => Real.sqrt (K ^ 2 *
        massSq (μ i) ((f - walkSeq μ w hW hPos f).val i))) l (𝓝 0) := by
      have h := (hD.const_mul (K ^ 2)).sqrt
      simpa only [mul_zero, Real.sqrt_zero] using h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
    · exact fun i => dirichletSq_nonneg (w i) _ (hW.edge_nonneg i)
    · exact fun i => energy_le_bounded_defect (μ i) (w i) (f.val i) (hPos i)
        (hW.row_sum i) (hW.symmetric i) (hSum i) K (hK i)

/-- The actual fixed classes of the arbitrary positive-weight
reversible walk form the checked unital star algebra. This does not
yet assert a completed Hilbert realization or a von Neumann representation. -/
theorem mem_invariantAlgebra_iff_fixed (hSum : ∀ i, ∑ x, μ i x = 1)
    (a : Quot μ hW.mass_nonneg l) :
    a ∈ invariantAlgebra μ w hW l ↔ quotientWalk μ w hW hPos l a = a := by
  induction a using Quotient.inductionOn' with
  | _ f =>
    change mkClass μ hW.mass_nonneg l f ∈ invariantAlgebra μ w hW l ↔
      mkClass μ hW.mass_nonneg l (walkSeq μ w hW hPos f) = mkClass μ hW.mass_nonneg l f
    rw [mem_invariantAlgebra_iff, eq_comm, mkClass_eq_iff,
      energyNull_iff_walk_defect μ w hW hPos l hSum]

end Sequences

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
