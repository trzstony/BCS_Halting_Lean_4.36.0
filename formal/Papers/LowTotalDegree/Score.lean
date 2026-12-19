module

public import Papers.LowTotalDegree.Choi
import Mathlib.Tactic

/-!
# The score of Theorem 2.1 (`label-free-final`): parallel sums and concavity

Source: revised `label-free-final.tex`, Section 2 ("Two elementary matrix facts", "The score",
"Minimax").

The parallel sum is defined through its variational quadratic form,
`⟨v, (P:Q) v⟩ = inf_{x+y=v} (⟨x,Px⟩ + ⟨y,Qy⟩)`. The score `u(x,y) = ℓ(𝓕(x,y))` uses only such
quadratic forms. `ℓ(H) = tr(μHμ*)/n` is a nonnegative combination of quadratic forms of `H`, and
the congruence by `I ⊗ W` moves the test vectors. So everything below works at the
quadratic-form level, and no pseudo-inverse is needed.

## Main results

* `par_nonneg`, `par_le`, `par_le_left`, `par_le_right` — `0 ≤ ⟨v,(P:Q)v⟩ ≤ ⟨x,Px⟩+⟨v−x,Q(v−x)⟩`.
* `par_mono_left`, `par_mono_right` — monotone in both arguments (Loewner order).
* `par_concave` — **joint concavity**:
  `t(P:Q) + (1−t)(P':Q') ⪯ (tP+(1−t)P') : (tQ+(1−t)Q')`.
* `par_smul` — homogeneity `(cP):(cQ) = c(P:Q)` for `c > 0`.
* `par_usc` — `θ ↦ ⟨v, (A θ : B θ) v⟩` is upper semicontinuous when `A`, `B` are continuous and
  positive.
* `score_concave`, `score_usc` — a score that is a nonnegative combination of parallel-sum
  quadratic forms of affine positive data is concave and upper semicontinuous. This covers
  `u(·, y)` by `(eq:score)`.
* `minimax_of_antisymm` — the minimax step of Section 2.1 from concavity and upper
  semicontinuity in the first argument and `u(x,y) + u(y,x) = 1` alone. Convexity and lower
  semicontinuity in the second argument follow, as the source says ("Symmetry gives continuity
  and convexity in `y`").
-/

@[expose] public section

namespace Papers.LowTotalDegree.Score

open Matrix Finset Filter Topology
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `re ⟨x, P x⟩`. -/
noncomputable def qf (P : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (star x ⬝ᵥ (P *ᵥ x)).re

/-- The quadratic form of the parallel sum, `⟨v, (P:Q) v⟩ = inf_x (⟨x,Px⟩ + ⟨v−x,Q(v−x)⟩)`. -/
noncomputable def par (P Q : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  ⨅ x : ι → ℂ, (qf P x + qf Q (v - x))

lemma qf_nonneg {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (x : ι → ℂ) : 0 ≤ qf P x := by
  have := hP.re_dotProduct_nonneg x
  simpa [qf, RCLike.re_to_complex] using this

lemma qf_add (P Q : Matrix ι ι ℂ) (x : ι → ℂ) : qf (P + Q) x = qf P x + qf Q x := by
  simp [qf, add_mulVec, dotProduct_add]

lemma qf_smul (t : ℝ) (P : Matrix ι ι ℂ) (x : ι → ℂ) : qf ((t : ℂ) • P) x = t * qf P x := by
  simp [qf, smul_mulVec, dotProduct_smul]

lemma qf_sub (P Q : Matrix ι ι ℂ) (x : ι → ℂ) : qf (P - Q) x = qf P x - qf Q x := by
  simp [qf, sub_mulVec, dotProduct_sub]

lemma bdd {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (v : ι → ℂ) :
    BddBelow (Set.range fun x : ι → ℂ => qf P x + qf Q (v - x)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact add_nonneg (qf_nonneg hP x) (qf_nonneg hQ _)⟩

lemma par_nonneg {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (v : ι → ℂ) :
    0 ≤ par P Q v :=
  le_ciInf fun x => add_nonneg (qf_nonneg hP x) (qf_nonneg hQ _)

lemma par_le {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (v x : ι → ℂ) :
    par P Q v ≤ qf P x + qf Q (v - x) :=
  ciInf_le (bdd hP hQ v) x

lemma qf_zero (P : Matrix ι ι ℂ) : qf P 0 = 0 := by simp [qf]

/-- `P:Q ⪯ P`. -/
lemma par_le_left {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (v : ι → ℂ) :
    par P Q v ≤ qf P v := by
  have := par_le hP hQ v v
  rwa [sub_self, qf_zero, add_zero] at this

/-- `P:Q ⪯ Q`. -/
lemma par_le_right {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (v : ι → ℂ) :
    par P Q v ≤ qf Q v := by
  have := par_le hP hQ v 0
  rwa [sub_zero, qf_zero, zero_add] at this

/-- **Monotonicity in the first argument.** -/
lemma par_mono_left {P P' Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPP : (P' - P).PosSemidef) (v : ι → ℂ) : par P Q v ≤ par P' Q v := by
  have hP' : P'.PosSemidef := by simpa using hP.add hPP
  refine le_ciInf fun x => (par_le hP hQ v x).trans ?_
  have := qf_nonneg hPP x
  rw [qf_sub] at this
  linarith

/-- **Monotonicity in the second argument.** -/
lemma par_mono_right {P Q Q' : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hQQ : (Q' - Q).PosSemidef) (v : ι → ℂ) : par P Q v ≤ par P Q' v := by
  refine le_ciInf fun x => (par_le hP hQ v x).trans ?_
  have := qf_nonneg hQQ (v - x)
  rw [qf_sub] at this
  linarith

/-- **Joint concavity of the parallel sum.** The infimum of a sum is at least the sum of the
infima. -/
theorem par_concave {P Q P' Q' : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hP' : P'.PosSemidef) (hQ' : Q'.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (v : ι → ℂ) :
    a * par P Q v + b * par P' Q' v ≤
      par ((a : ℂ) • P + (b : ℂ) • P') ((a : ℂ) • Q + (b : ℂ) • Q') v := by
  refine le_ciInf fun x => ?_
  rw [qf_add, qf_add, qf_smul, qf_smul, qf_smul, qf_smul]
  have h1 := mul_le_mul_of_nonneg_left (par_le hP hQ v x) ha
  have h2 := mul_le_mul_of_nonneg_left (par_le hP' hQ' v x) hb
  linarith

/-- **Homogeneity.** -/
theorem par_smul {P Q : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) (v : ι → ℂ) :
    par ((c : ℂ) • P) ((c : ℂ) • Q) v = c * par P Q v := by
  simp only [par, qf_smul, ← mul_add]
  rw [Real.mul_iInf_of_nonneg hc.le]

/-- **Upper semicontinuity.** For continuous positive data, `θ ↦ ⟨v, (A θ : B θ) v⟩` is upper
semicontinuous: it is an infimum of continuous functions, bounded below by `0`. -/
theorem par_usc {E : Type*} [TopologicalSpace E] {X : Set E} {A B : E → Matrix ι ι ℂ}
    (hA : Continuous A) (hB : Continuous B) (hAp : ∀ θ ∈ X, (A θ).PosSemidef)
    (hBp : ∀ θ ∈ X, (B θ).PosSemidef) (v : ι → ℂ) :
    UpperSemicontinuousOn (fun θ => par (A θ) (B θ) v) X := by
  refine upperSemicontinuousOn_ciInf (fun θ hθ => bdd (hAp θ hθ) (hBp θ hθ) v) fun x => ?_
  refine (Continuous.continuousOn ?_).upperSemicontinuousOn
  unfold qf
  fun_prop

/-! ### The score -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An affine matrix-valued map on `X`. -/
def IsAffineOn (X : Set E) (A : E → Matrix ι ι ℂ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    A (a • x + b • y) = (a : ℂ) • A x + (b : ℂ) • A y

/-- **Concavity of the score in its first argument.** A nonnegative combination of parallel-sum
quadratic forms of affine positive data is concave. By `(eq:score)`, `u(·, y)` has this form:
`A(Φ, R) = C_Φ ⊗ I`, `B(Φ, R) = C_R ⊗ D'^{-1}`, with test vectors `(I ⊗ W)^* μ^* e_k`. -/
theorem score_concave {X : Set E} (hX : Convex ℝ X) {κ : Type*} [Fintype κ]
    {A B : E → Matrix ι ι ℂ} (hA : IsAffineOn X A) (hB : IsAffineOn X B)
    (hAp : ∀ x ∈ X, (A x).PosSemidef) (hBp : ∀ x ∈ X, (B x).PosSemidef)
    (c : κ → ℝ) (hc : ∀ k, 0 ≤ c k) (w : κ → ι → ℂ) :
    ConcaveOn ℝ X (fun x => ∑ k, c k * par (A x) (B x) (w k)) := by
  refine ⟨hX, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hA x hx y hy a b ha hb hab, hB x hx y hy a b ha hb hab]
  have := par_concave (hAp x hx) (hBp x hx) (hAp y hy) (hBp y hy) ha hb (w k)
  have hk := mul_le_mul_of_nonneg_left this (hc k)
  nlinarith

omit [AddCommGroup E] [Module ℝ E] in
/-- **Upper semicontinuity of the score in its first argument.** -/
theorem score_usc [TopologicalSpace E] {X : Set E} {κ : Type*} [Fintype κ]
    {A B : E → Matrix ι ι ℂ} (hA : Continuous A) (hB : Continuous B)
    (hAp : ∀ x ∈ X, (A x).PosSemidef) (hBp : ∀ x ∈ X, (B x).PosSemidef)
    (c : κ → ℝ) (hc : ∀ k, 0 ≤ c k) (w : κ → ι → ℂ) :
    UpperSemicontinuousOn (fun x => ∑ k, c k * par (A x) (B x) (w k)) X := by
  classical
  induction (univ : Finset κ) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousOn_const.upperSemicontinuousOn
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    refine UpperSemicontinuousOn.add ?_ ih
    intro x hx y hy
    -- `c k * par` is upper semicontinuous since `c k ≥ 0`
    rcases (hc k).eq_or_lt with h0 | hpos
    · simp only [← h0, zero_mul] at hy ⊢
      exact Eventually.of_forall fun _ => hy
    · have hlt : par (A x) (B x) (w k) < y / c k := by
        rw [lt_div_iff₀ hpos]; linarith
      have := par_usc hA hB hAp hBp (w k) x hx (y / c k) hlt
      filter_upwards [this] with z hz
      have hz' : par (A z) (B z) (w k) < y / c k := hz
      rw [lt_div_iff₀ hpos] at hz'
      linarith

/-! ### Minimax from antisymmetry -/

/-- `1 − f` is lower semicontinuous when `f` is upper semicontinuous. -/
lemma lsc_one_sub {F : Type*} [TopologicalSpace F] {f : F → ℝ} {s : Set F}
    (hf : UpperSemicontinuousOn f s) : LowerSemicontinuousOn (fun x => 1 - f x) s := by
  intro x hx y hy
  filter_upwards [hf x hx (1 - y) (by linarith)] with z hz
  linarith

/-- **Minimax (Section 2.1) from antisymmetry.** If `u(x,y) + u(y,x) = 1` on a nonempty compact
convex `X`, and `u(·, x)` is concave and upper semicontinuous, then some `x ∈ X` has
`u(z, x) ≤ 1/2` for all `z ∈ X`. -/
theorem minimax_of_antisymm [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {X : Set E} (hne : X.Nonempty) (hconv : Convex ℝ X) (hcomp : IsCompact X) (u : E → E → ℝ)
    (hanti : ∀ x ∈ X, ∀ y ∈ X, u x y + u y x = 1)
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun z => u z x) X)
    (hccv : ∀ x ∈ X, ConcaveOn ℝ X (fun z => u z x)) :
    ∃ x ∈ X, ∀ z ∈ X, u z x ≤ 1 / 2 := by
  refine Choi.minimax_half hne hconv hcomp u (fun x hx => by linarith [hanti x hx x hx])
    (fun z hz => ?_) (fun z hz => ?_) husc hccv
  · have h := lsc_one_sub (husc z hz)
    intro x hx
    have hx' := h x hx
    intro y hy
    have hxz : u z x = 1 - u x z := by linarith [hanti z hz x hx]
    rw [hxz] at hy
    filter_upwards [hx' y hy, self_mem_nhdsWithin] with w hw hwX
    rw [show u z w = 1 - u w z by linarith [hanti z hz w hwX]]
    exact hw
  · have h : ConvexOn ℝ X (fun x => 1 - u x z) := by
      have := ((neg_convexOn_iff).mpr (hccv z hz)).add_const 1
      exact this.congr fun x _ => by simp; ring
    exact h.congr fun x hx => by linarith [hanti z hz x hx]

end Papers.LowTotalDegree.Score
