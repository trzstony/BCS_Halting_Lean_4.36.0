module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Two ways to compare predictions (`tensor-stability`, revised Section 3)

Source: revised `tensor-stability.tex`, Section 3: the identity `(eq:distance)` with its chain
bound, and Lemma 3.1 (`lem:gram`, "Comparison on a positive vector").

## Gram vectors

Both comparisons have the form `w − re⟪v_M, v_N⟫` for vectors of squared norm at most `w`.
Extending each occurrence to norm `√w` in a fresh orthogonal direction gives squared distance
`2(w − re⟪v_M, v_N⟫)`, so the square roots satisfy the triangle inequality, including repeated
occurrences (`gram_triangle`), and Cauchy–Schwarz gives `gram_self`.

For Lemma 3.1, `X ⪰ 0` is written `X = BᴴB` and `v_M = (B M_a Bᴴ)_a`. This list has the same Gram
data as the source's `(X^{1/2} M_a X^{1/2})_a` and avoids matrix square roots.

## Main results

* `gram_triangle`, `gram_self` — the abstract Gram-vector facts.
* `distance_identity` — `(eq:distance)`:
  `2 Pr_ψ[M ≠ N] = D_ψ(M) + D_ψ(N) + ∑_a ‖(M_a − N_a)ψ‖²`.
* `disagree_eq_offDiag` — `Pr_ψ[M ≠ N]` is the off-diagonal mass `∑_{a ≠ b} re⟪M_aψ, N_bψ⟫`.
* `disagree_triangle` — the triangle bound for `√Pr` (given nonnegative defects), and
  `chain_sq_le` — the endpoint of a `k`-edge chain costs at most `k` times the sum.
* `dsq_comm` — `d_X(M,N)` is symmetric.
* `gram_lemma_triangle` — **Lemma 3.1**: `d_X(M,H) ≤ d_X(M,N) + d_X(N,H)`.
* `gram_lemma_self` — **Lemma 3.1**: `d_X(M,M)² ≤ 2 d_X(M,N)²`.
* `gram_lemma_commutator` — **Lemma 3.1**: for projective `M`,
  `∑_a ‖[M_a, X]‖²_HS = 2 d_X(M,M)²`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Comparison

open Real Finset

/-! ### Gram vectors -/

section Gram

variable {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- A vector extended by three extra coordinates. -/
noncomputable def ext3 (x : F) (v : Fin 3 → 𝕜) : WithLp 2 (F × EuclideanSpace 𝕜 (Fin 3)) :=
  WithLp.toLp 2 (x, WithLp.toLp 2 v)

omit [InnerProductSpace 𝕜 F] in
lemma norm_ext3_sub_sq (x y : F) (v u : Fin 3 → 𝕜) :
    ‖ext3 x v - ext3 y u‖ ^ 2 = ‖x - y‖ ^ 2 + ∑ i, ‖v i - u i‖ ^ 2 := by
  have : ext3 x v - ext3 y u = ext3 (x - y) (v - u) := rfl
  rw [this, WithLp.prod_norm_sq_eq_of_L2]
  simp [ext3, EuclideanSpace.norm_sq_eq]

/-- The extended distance: with `p² = w − ‖x‖²`, `q² = w − ‖y‖²` in different coordinates,
the squared distance is `2(w − re⟪x, y⟫)`. -/
lemma ext_dist_sq {w : ℝ} {x y : F} (hx : ‖x‖ ^ 2 ≤ w) (hy : ‖y‖ ^ 2 ≤ w) {i j : Fin 3}
    (hij : i ≠ j) :
    ‖ext3 x (Pi.single i (√(w - ‖x‖ ^ 2) : 𝕜)) - ext3 y (Pi.single j (√(w - ‖y‖ ^ 2) : 𝕜))‖ ^ 2 =
      2 * (w - RCLike.re ⟪x, y⟫) := by
  rw [norm_ext3_sub_sq, @norm_sub_sq 𝕜]
  have hsum : ∑ k, ‖(Pi.single i (√(w - ‖x‖ ^ 2) : 𝕜) : Fin 3 → 𝕜) k -
      (Pi.single j (√(w - ‖y‖ ^ 2) : 𝕜) : Fin 3 → 𝕜) k‖ ^ 2 =
      (w - ‖x‖ ^ 2) + (w - ‖y‖ ^ 2) := by
    have hpt : ∀ k, ‖(Pi.single i (√(w - ‖x‖ ^ 2) : 𝕜) : Fin 3 → 𝕜) k -
        (Pi.single j (√(w - ‖y‖ ^ 2) : 𝕜) : Fin 3 → 𝕜) k‖ ^ 2 =
        (if k = i then w - ‖x‖ ^ 2 else 0) + (if k = j then w - ‖y‖ ^ 2 else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp [hij, sq_abs, sq_sqrt (sub_nonneg.mpr hx)]
      · by_cases hkj : k = j
        · subst hkj
          simp [hki, sq_abs, sq_sqrt (sub_nonneg.mpr hy)]
        · simp [hki, hkj]
    simp only [hpt, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [hsum]; ring

/-- **The Gram triangle inequality.** If `‖a‖², ‖b‖², ‖c‖² ≤ w`, then
`√(w − re⟪a,c⟫) ≤ √(w − re⟪a,b⟫) + √(w − re⟪b,c⟫)`, also when some of `a, b, c` coincide. -/
theorem gram_triangle {w : ℝ} {a b c : F} (ha : ‖a‖ ^ 2 ≤ w) (hb : ‖b‖ ^ 2 ≤ w)
    (hc : ‖c‖ ^ 2 ≤ w) :
    √(w - RCLike.re ⟪a, c⟫) ≤ √(w - RCLike.re ⟪a, b⟫) + √(w - RCLike.re ⟪b, c⟫) := by
  set A := ext3 a (Pi.single 0 (√(w - ‖a‖ ^ 2) : 𝕜))
  set B := ext3 b (Pi.single 1 (√(w - ‖b‖ ^ 2) : 𝕜))
  set C := ext3 c (Pi.single 2 (√(w - ‖c‖ ^ 2) : 𝕜))
  have hAC := ext_dist_sq (𝕜 := 𝕜) ha hc (i := 0) (j := 2) (by decide)
  have hAB := ext_dist_sq (𝕜 := 𝕜) ha hb (i := 0) (j := 1) (by decide)
  have hBC := ext_dist_sq (𝕜 := 𝕜) hb hc (i := 1) (j := 2) (by decide)
  have key : ∀ (x y : F) (P Q : WithLp 2 (F × EuclideanSpace 𝕜 (Fin 3))),
      ‖P - Q‖ ^ 2 = 2 * (w - RCLike.re ⟪x, y⟫) → √(w - RCLike.re ⟪x, y⟫) = ‖P - Q‖ / √2 := by
    intro x y P Q h
    have h2 : (0 : ℝ) < √2 := by positivity
    rw [eq_div_iff h2.ne', ← sqrt_mul' _ (by norm_num), ← sqrt_sq (norm_nonneg (P - Q)), h,
      mul_comm]
  rw [key a c A C hAC, key a b A B hAB, key b c B C hBC, ← add_div]
  gcongr
  exact norm_sub_le_norm_sub_add_norm_sub A B C

/-- **The self-comparison.** If `‖a‖², ‖b‖² ≤ w`, then `w − ‖a‖² ≤ 2(w − re⟪a,b⟫)`; this is the
source's `(w − d_X(M,N)²)² ≤ w(w − d_X(M,M)²)` after Cauchy–Schwarz. -/
theorem gram_self {w : ℝ} {a b : F} (ha : ‖a‖ ^ 2 ≤ w) (hb : ‖b‖ ^ 2 ≤ w) :
    w - ‖a‖ ^ 2 ≤ 2 * (w - RCLike.re ⟪a, b⟫) := by
  have hw : 0 ≤ w := le_trans (sq_nonneg _) ha
  have hcs : RCLike.re ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := re_inner_le_norm a b
  have hbw : ‖b‖ ≤ √w := le_sqrt_of_sq_le hb
  have h1 : ‖a‖ * ‖b‖ ≤ ‖a‖ * √w := mul_le_mul_of_nonneg_left hbw (norm_nonneg a)
  nlinarith [sq_nonneg (√w - ‖a‖), sq_sqrt hw]

end Gram

/-! ### `(eq:distance)` -/

section Distance

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ι : Type*} [Fintype ι]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The defect `D_ψ(M) = ‖ψ‖² − ∑_a ‖M_aψ‖²`. -/
noncomputable def defect (M : ι → E →ₗ[𝕜] E) (ψ : E) : ℝ := ‖ψ‖ ^ 2 - ∑ a, ‖M a ψ‖ ^ 2

/-- The unnormalized disagreement `Pr_ψ[M ≠ N] = ‖ψ‖² − ∑_a re⟪M_aψ, N_aψ⟫`. For POVMs on opposite
tensor factors, `⟪M_aψ, N_aψ⟫ = ⟪ψ, (M_a ⊗ N_a)ψ⟫` is the probability of the outcome pair
`(a, a)`. -/
noncomputable def disagree (M N : ι → E →ₗ[𝕜] E) (ψ : E) : ℝ :=
  ‖ψ‖ ^ 2 - ∑ a, RCLike.re ⟪M a ψ, N a ψ⟫

/-- **`(eq:distance)`.** `2 Pr_ψ[M ≠ N] = D_ψ(M) + D_ψ(N) + ∑_a ‖(M_a − N_a)ψ‖²`. -/
theorem distance_identity (M N : ι → E →ₗ[𝕜] E) (ψ : E) :
    2 * disagree M N ψ = defect M ψ + defect N ψ + ∑ a, ‖(M a - N a) ψ‖ ^ 2 := by
  simp only [disagree, defect, LinearMap.sub_apply, @norm_sub_sq 𝕜, sum_add_distrib,
    sum_sub_distrib, ← mul_sum]
  ring

/-- The disagreement is the off-diagonal mass, given `∑_a M_a = ∑_b N_b = id`. -/
theorem disagree_eq_offDiag [DecidableEq ι] (M N : ι → E →ₗ[𝕜] E) (ψ : E)
    (hM : ∑ a, M a = LinearMap.id) (hN : ∑ b, N b = LinearMap.id) :
    disagree M N ψ = ∑ a, ∑ b ∈ univ.erase a, RCLike.re ⟪M a ψ, N b ψ⟫ := by
  have hψ : ‖ψ‖ ^ 2 = ∑ a, ∑ b, RCLike.re ⟪M a ψ, N b ψ⟫ := by
    have h1 : ψ = ∑ a, M a ψ := by
      conv_lhs => rw [← LinearMap.id_apply (R := 𝕜) ψ, ← hM]
      rw [LinearMap.sum_apply]
    have h2 : ψ = ∑ b, N b ψ := by
      conv_lhs => rw [← LinearMap.id_apply (R := 𝕜) ψ, ← hN]
      rw [LinearMap.sum_apply]
    have h3 : ⟪ψ, ψ⟫ = ⟪∑ a, M a ψ, ∑ b, N b ψ⟫ := by rw [← h1, ← h2]
    rw [@norm_sq_eq_re_inner 𝕜, h3, sum_inner, map_sum]
    exact sum_congr rfl fun a _ => by rw [inner_sum, map_sum]
  rw [disagree, hψ, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← add_sum_erase _ _ (mem_univ a)]
  ring

/-- The Gram vector `(M_aψ)_a`. -/
noncomputable def gramVec (M : ι → E →ₗ[𝕜] E) (ψ : E) : PiLp 2 (fun _ : ι => E) :=
  WithLp.toLp 2 fun a => M a ψ

lemma norm_gramVec_sq (M : ι → E →ₗ[𝕜] E) (ψ : E) :
    ‖gramVec M ψ‖ ^ 2 = ∑ a, ‖M a ψ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

lemma re_inner_gramVec (M N : ι → E →ₗ[𝕜] E) (ψ : E) :
    RCLike.re ⟪gramVec M ψ, gramVec N ψ⟫ = ∑ a, RCLike.re ⟪M a ψ, N a ψ⟫ := by
  rw [PiLp.inner_apply, map_sum]; rfl

/-- **The triangle bound behind `(eq:distance)`.** Appending `√D_ψ` in a fresh direction for each
occurrence, `√Pr` satisfies the triangle inequality whenever the defects are nonnegative (as they
are for POVMs). Along a chain alternating sides this bounds the endpoint error. -/
theorem disagree_triangle (M N H : ι → E →ₗ[𝕜] E) (ψ : E) (hM : 0 ≤ defect M ψ)
    (hN : 0 ≤ defect N ψ) (hH : 0 ≤ defect H ψ) :
    √(disagree M H ψ) ≤ √(disagree M N ψ) + √(disagree N H ψ) := by
  have h : ∀ P : ι → E →ₗ[𝕜] E, 0 ≤ defect P ψ → ‖gramVec P ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    intro P hP; rw [norm_gramVec_sq]; unfold defect at hP; linarith
  have := gram_triangle (𝕜 := 𝕜) (h M hM) (h N hN) (h H hH)
  simpa only [re_inner_gramVec, disagree] using this

/-- **The chain bound.** The endpoint error of a chain of `k` edges is at most `k` times the sum
of the edge errors: `(∑_{i<k} √e_i)² ≤ k ∑_{i<k} e_i`. -/
theorem chain_sq_le (k : ℕ) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∑ i ∈ range k, √(e i)) ^ 2 ≤ k * ∑ i ∈ range k, e i := by
  have := sq_sum_le_card_mul_sum_sq (s := range k) (f := fun i => √(e i))
  simpa [card_range, sq_sqrt (he _)] using this

end Distance

/-! ### Lemma 3.1 (`lem:gram`) -/

section GramLemma

open Matrix
open scoped MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]

/-- A POVM: positive effects summing to the identity. -/
def IsPOVM (M : ι → Matrix n n ℂ) : Prop := (∀ a, (M a).PosSemidef) ∧ ∑ a, M a = 1

/-- `d_X(M,N)² = tr X² − ∑_a tr(M_a X N_a X)` (real part). -/
noncomputable def dsq (X : Matrix n n ℂ) (M N : ι → Matrix n n ℂ) : ℝ :=
  (X * X).trace.re - ∑ a, (M a * X * N a * X).trace.re

omit [DecidableEq n] in
/-- **`d_X` is symmetric in the two lists.** -/
theorem dsq_comm (X : Matrix n n ℂ) (M N : ι → Matrix n n ℂ) : dsq X M N = dsq X N M := by
  unfold dsq
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [show M a * X * N a * X = (M a * X) * (N a * X) by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Flattening a list of matrices into a Euclidean vector. -/
noncomputable def vecList (P : ι → Matrix n n ℂ) : EuclideanSpace ℂ (ι × n × n) :=
  WithLp.toLp 2 fun x => P x.1 x.2.1 x.2.2

omit [DecidableEq n] in
lemma inner_vecList (P Q : ι → Matrix n n ℂ) :
    inner ℂ (vecList P) (vecList Q) = ∑ a, ((P a)ᴴ * Q a).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Matrix.trace]
  simp only [vecList, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, RCLike.inner_apply,
    RCLike.star_def]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm]

omit [DecidableEq n] in
lemma re_trace_mul_nonneg {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  have h := (hP.mul_mul_conjTranspose_same C).trace_nonneg
  have e : (P * Q).trace = (C * P * Cᴴ).trace := by
    rw [hC, star_eq_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

omit [DecidableEq n] in
/-- The Gram data of Lemma 3.1, with `X = BᴴB` and `P_a = B M_a Bᴴ`. -/
lemma trace_factor (B : Matrix n n ℂ) (M N : Matrix n n ℂ) :
    (M * (Bᴴ * B) * N * (Bᴴ * B)).trace = ((B * M * Bᴴ) * (B * N * Bᴴ)).trace := by
  rw [show B * M * Bᴴ * (B * N * Bᴴ) = B * (M * Bᴴ * B * N * Bᴴ) by simp only [Matrix.mul_assoc],
    trace_mul_comm B]
  simp only [Matrix.mul_assoc]

lemma norm_vecList_sq_le {B : Matrix n n ℂ} {M : ι → Matrix n n ℂ} (hM : IsPOVM M) :
    ‖vecList fun a => B * M a * Bᴴ‖ ^ 2 ≤ ((Bᴴ * B) * (Bᴴ * B)).trace.re := by
  set P : ι → Matrix n n ℂ := fun a => B * M a * Bᴴ with hPdef
  have hP : ∀ a, (P a).PosSemidef := fun a => (hM.1 a).mul_mul_conjTranspose_same B
  have hPh : ∀ a, (P a)ᴴ = P a := fun a => (hP a).isHermitian.eq
  have hsum : ∑ a, P a = B * Bᴴ := by
    simp only [hPdef, ← Finset.sum_mul, ← Finset.mul_sum, hM.2, Matrix.mul_one]
  rw [@norm_sq_eq_re_inner ℂ, inner_vecList, map_sum]
  simp only [hPh]
  have hZ : ((Bᴴ * B) * (Bᴴ * B)).trace.re = ∑ a, ∑ b, (P a * P b).trace.re := by
    have : ((Bᴴ * B) * (Bᴴ * B)).trace = ((B * Bᴴ) * (B * Bᴴ)).trace := by
      simpa using trace_factor B 1 1
    rw [this, ← hsum, Finset.sum_mul, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]
  rw [hZ]
  refine sum_le_sum fun a _ => ?_
  exact single_le_sum (f := fun b => (P a * P b).trace.re)
    (fun b _ => re_trace_mul_nonneg (hP a) (hP b)) (mem_univ a)

lemma dsq_eq_gram {B : Matrix n n ℂ} (M N : ι → Matrix n n ℂ) (hM : IsPOVM M) :
    dsq (Bᴴ * B) M N = ((Bᴴ * B) * (Bᴴ * B)).trace.re -
      RCLike.re (inner ℂ (vecList fun a => B * M a * Bᴴ) (vecList fun a => B * N a * Bᴴ)) := by
  rw [dsq, inner_vecList, map_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [((hM.1 a).mul_mul_conjTranspose_same B).isHermitian.eq, trace_factor]
  rfl

/-- **Lemma 3.1, triangle inequality.** For POVMs `M, N, H` and `X ⪰ 0`,
`d_X(M,H) ≤ d_X(M,N) + d_X(N,H)`. -/
theorem gram_lemma_triangle {X : Matrix n n ℂ} (hX : X.PosSemidef) {M N H : ι → Matrix n n ℂ}
    (hM : IsPOVM M) (hN : IsPOVM N) (hH : IsPOVM H) :
    √(dsq X M H) ≤ √(dsq X M N) + √(dsq X N H) := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [star_eq_conjTranspose]
  rw [dsq_eq_gram M H hM, dsq_eq_gram M N hM, dsq_eq_gram N H hN]
  exact gram_triangle (norm_vecList_sq_le hM) (norm_vecList_sq_le hN) (norm_vecList_sq_le hH)

/-- `d_X(M,N)² ≥ 0`. -/
theorem dsq_nonneg {X : Matrix n n ℂ} (hX : X.PosSemidef) {M N : ι → Matrix n n ℂ}
    (hM : IsPOVM M) (hN : IsPOVM N) : 0 ≤ dsq X M N := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [star_eq_conjTranspose, dsq_eq_gram M N hM]
  have h1 := norm_vecList_sq_le (B := B) hM
  have h2 := norm_vecList_sq_le (B := B) hN
  have hcs := re_inner_le_norm (𝕜 := ℂ) (vecList fun a => B * M a * Bᴴ)
    (vecList fun a => B * N a * Bᴴ)
  set w := ((Bᴴ * B) * (Bᴴ * B)).trace.re
  have hw : 0 ≤ w := le_trans (sq_nonneg _) h1
  have ha : ‖vecList fun a => B * M a * Bᴴ‖ ≤ √w := le_sqrt_of_sq_le h1
  have hb : ‖vecList fun a => B * N a * Bᴴ‖ ≤ √w := le_sqrt_of_sq_le h2
  have := mul_le_mul ha hb (norm_nonneg _) (sqrt_nonneg _)
  rw [mul_self_sqrt hw] at this
  linarith

/-- **Lemma 3.1, self-comparison.** `d_X(M,M)² ≤ 2 d_X(M,N)²`. -/
theorem gram_lemma_self {X : Matrix n n ℂ} (hX : X.PosSemidef) {M N : ι → Matrix n n ℂ}
    (hM : IsPOVM M) (hN : IsPOVM N) : dsq X M M ≤ 2 * dsq X M N := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [star_eq_conjTranspose, dsq_eq_gram M M hM, dsq_eq_gram M N hM, inner_self_eq_norm_sq]
  exact gram_self (norm_vecList_sq_le hM) (norm_vecList_sq_le hN)

/-- **Lemma 3.1, commutators.** If `X` is Hermitian and `M` is projective,
`∑_a ‖[M_a, X]‖²_HS = 2 d_X(M,M)²`. -/
theorem gram_lemma_commutator {X : Matrix n n ℂ} (hX : X.IsHermitian) {M : ι → Matrix n n ℂ}
    (hMh : ∀ a, (M a).IsHermitian) (hMp : ∀ a, M a * M a = M a) (hsum : ∑ a, M a = 1) :
    ∑ a, ((M a * X - X * M a)ᴴ * (M a * X - X * M a)).trace.re = 2 * dsq X M M := by
  have hpt : ∀ a, ((M a * X - X * M a)ᴴ * (M a * X - X * M a)).trace =
      2 * (M a * (X * X)).trace - 2 * (M a * X * M a * X).trace := by
    intro a
    have hc : (M a * X - X * M a)ᴴ = X * M a - M a * X := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX.eq, (hMh a).eq]
    rw [hc]
    have e1 : (X * M a * (M a * X)).trace = (M a * (X * X)).trace := by
      rw [show X * M a * (M a * X) = X * (M a * M a * X) by simp only [Matrix.mul_assoc],
        trace_mul_comm, hMp a, Matrix.mul_assoc]
    have e2 : (M a * X * (X * M a)).trace = (M a * (X * X)).trace := by
      rw [trace_mul_comm, show X * M a * (M a * X) = X * (M a * M a * X) by
        simp only [Matrix.mul_assoc], trace_mul_comm, hMp a, Matrix.mul_assoc]
    have e3 : (X * M a * (X * M a)).trace = (M a * X * M a * X).trace := by
      rw [show X * M a * (X * M a) = X * (M a * X * M a) by simp only [Matrix.mul_assoc],
        trace_mul_comm]
    have e4 : (M a * X * (M a * X)).trace = (M a * X * M a * X).trace := by
      simp only [Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, e1, e2, e3, e4]
    ring
  have hXX : ∑ a, (M a * (X * X)).trace = (X * X).trace := by
    rw [← trace_sum, ← Finset.sum_mul, hsum, Matrix.one_mul]
  simp only [hpt, dsq]
  rw [← hXX]
  simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re]
  norm_num
  rw [mul_sub, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]

end GramLemma

end Papers.LowTotalDegree.Comparison
