module

public import Papers.LowTotalDegree.QuadForm
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Lemma 2.2: the resolvent inequality

Source: revised `label-free-final.tex`, Section 2.2, Lemma `lem:frac` and its proof.

## Setting

`D ≻ 0` has finitely many spectral atoms `e_k` (`k : κ`) with values `d_k > 0`. For each atom,
`Ψ_k = Ψ(e_k)` is a positive linear map on `M_n(ℂ)`, self-adjoint for the Hilbert–Schmidt inner
product, and `∑_k Ψ_k(I) = I`. With `M_k = Ψ_k(I)` and the normalized trace `t = tr/n`,
`p(e_a ⊗ e_b ⊗ e_c) = t(M_a Ψ_b(M_c))`, so that
`p(D₂/H) = ∑_{abc} p_{abc} d_b/(d_a + d_b + d_c)`.

## Main results

* `resolvent_middle` — **Lemma 2.2, first claim**: `p(D₂/H) > 1/6`.
* `resolvent_outer` — **Lemma 2.2, second claim**:
  `p((D₂+D₃)/H) = ½(1 + p(D₂/H)) > 7/12`.

## Proof

As in the source: with `X_u = ∑ e^{-u d_k} M_k`, `Λ_u = ∑ d_k e^{-u d_k} Ψ_k`, `B_u = Λ_u(I)`,
`p(D₂/H) = ∫₀^∞ t(X_u Λ_u(X_u)) du` (Laplace), `t(X Λ(X)) = t((2X − X² − ½)B) + R(u)` with
`R ≥ 0` (`quad_nonneg`), and `∫₀^∞ t((2X − X² − ½)B) du = 1/6`. Here the last identity is
obtained by integrating the finite exponential sums term by term and symmetrizing with trace
cyclicity (`1 − 1/3 − 1/2`), which is equivalent to the source's `g(1) − g(0)` computation.
Strictness: `R(0) = ½ t(B₀) > 0` and `R` is continuous.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Matrix MeasureTheory Set Real
open scoped ComplexOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ]

set_option linter.unusedSectionVars false

/-- Data of Lemma 2.2. -/
structure ResolventData (n κ : Type*) [Fintype n] [DecidableEq n] [Fintype κ] where
  /-- `Ψ(e_k)` for each spectral atom. -/
  Ψ : κ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
  /-- The spectral values of `D`. -/
  d : κ → ℝ
  pos : ∀ k, IsPositiveMap (Ψ k)
  selfAdj : ∀ k, IsHSSelfAdjoint (Ψ k)
  unital : ∑ k, Ψ k 1 = 1
  d_pos : ∀ k, 0 < d k

omit [DecidableEq n] in
lemma card_pos_n : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos

namespace ResolventData

variable (R : ResolventData n κ)

/-- `M_k = Ψ(e_k)(I)`. -/
def M (k : κ) : Matrix n n ℂ := R.Ψ k 1

/-- `p(e_a ⊗ e_b ⊗ e_c) = t(M_a Ψ_b(M_c))` (real part; normalized trace). -/
noncomputable def p (a b c : κ) : ℝ :=
  (R.M a * R.Ψ b (R.M c)).trace.re / Fintype.card n

/-- `p(D₂/H)`. -/
noncomputable def middle : ℝ :=
  ∑ a, ∑ b, ∑ c, R.p a b c * (R.d b / (R.d a + R.d b + R.d c))

/-- `p((D₂+D₃)/H)`. -/
noncomputable def outer : ℝ :=
  ∑ a, ∑ b, ∑ c, R.p a b c * ((R.d b + R.d c) / (R.d a + R.d b + R.d c))

lemma M_psd (k : κ) : (R.M k).PosSemidef := R.pos k 1 Matrix.PosSemidef.one

lemma M_herm (k : κ) : (R.M k)ᴴ = R.M k := (R.M_psd k).isHermitian.eq

lemma sum_M : ∑ k, R.M k = 1 := R.unital


/-! ### Symmetries of the trace weights -/

/-- `Re tr(M_a M_b)` is symmetric. -/
lemma tr2_symm (a b : κ) : (R.M a * R.M b).trace.re = (R.M b * R.M a).trace.re := by
  rw [Matrix.trace_mul_comm]

/-- `Re tr(M_a M_b M_c)` is invariant under cyclic shifts. -/
lemma tr3_cycle (a b c : κ) :
    (R.M a * R.M b * R.M c).trace.re = (R.M b * R.M c * R.M a).trace.re := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Reversal: `tr(M_a Ψ_b(M_c)) = tr(M_c Ψ_b(M_a))`. -/
lemma p_reverse (a b c : κ) : R.p a b c = R.p c b a := by
  unfold p
  congr 2
  have h := R.selfAdj b (R.M a) (R.M c)
  rw [R.M_herm a, (R.pos b _ (R.M_psd a)).isHermitian.eq] at h
  rw [h, Matrix.trace_mul_comm]

/-- Reversal at the trace level. -/
lemma tr_reverse (a b c : κ) :
    (R.M a * R.Ψ b (R.M c)).trace = (R.M c * R.Ψ b (R.M a)).trace := by
  have h := R.selfAdj b (R.M a) (R.M c)
  rw [R.M_herm a, (R.pos b _ (R.M_psd a)).isHermitian.eq] at h
  rw [h, Matrix.trace_mul_comm]

/-- `∑_a tr M_a = tr I`. -/
lemma sum_tr1 : ∑ a, (R.M a).trace.re = Fintype.card n := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, R.sum_M]; simp

/-- `∑_{ab} tr(M_a M_b) = tr I`. -/
lemma sum_tr2 : ∑ a, ∑ b, (R.M a * R.M b).trace.re = Fintype.card n := by
  have : ∀ a, ∑ b, (R.M a * R.M b).trace.re = (R.M a).trace.re := fun a => by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, R.sum_M, Matrix.mul_one]
  simp_rw [this]; exact R.sum_tr1

/-- `∑_{abc} tr(M_a M_b M_c) = tr I`. -/
lemma sum_tr3 : ∑ a, ∑ b, ∑ c, (R.M a * R.M b * R.M c).trace.re = Fintype.card n := by
  have : ∀ a b, ∑ c, (R.M a * R.M b * R.M c).trace.re = (R.M a * R.M b).trace.re :=
    fun a b => by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, R.sum_M, Matrix.mul_one]
  simp_rw [this]; exact R.sum_tr2

lemma tr1_nonneg (a : κ) : 0 ≤ (R.M a).trace.re :=
  (Complex.nonneg_iff.mp (R.M_psd a).trace_nonneg).1

/-- **Two-factor symmetrization.** `∑ tr(M_a M_b) d_b/(d_a + d_b) = ½ tr I`. -/
lemma sym2 : ∑ a, ∑ b, (R.M a * R.M b).trace.re * (R.d b / (R.d a + R.d b)) =
    Fintype.card n / 2 := by
  have hswap : ∑ a, ∑ b, (R.M a * R.M b).trace.re * (R.d b / (R.d a + R.d b)) =
      ∑ a, ∑ b, (R.M a * R.M b).trace.re * (R.d a / (R.d a + R.d b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [R.tr2_symm, add_comm (R.d b)]
  have hsum : ∑ a, ∑ b, (R.M a * R.M b).trace.re * (R.d b / (R.d a + R.d b)) +
      ∑ a, ∑ b, (R.M a * R.M b).trace.re * (R.d a / (R.d a + R.d b)) = Fintype.card n := by
    rw [← R.sum_tr2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h : R.d a + R.d b ≠ 0 := by linarith [R.d_pos a, R.d_pos b]
    field_simp; ring
  linarith

/-- Cyclic relabeling of a triple sum. -/
lemma triple_cycle (g : κ → κ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, g b c a = ∑ a, ∑ b, ∑ c, g a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

/-- **Three-factor symmetrization.** `∑ tr(M_a M_b M_c) d_c/(d_a + d_b + d_c) = ⅓ tr I`. -/
lemma sym3 : ∑ a, ∑ b, ∑ c, (R.M a * R.M b * R.M c).trace.re *
      (R.d c / (R.d a + R.d b + R.d c)) = Fintype.card n / 3 := by
  set T : κ → κ → κ → ℝ := fun a b c => (R.M a * R.M b * R.M c).trace.re with hTdef
  have hT : ∀ a b c, T a b c = T b c a := R.tr3_cycle
  set g : κ → κ → κ → ℝ := fun a b c => T a b c * (R.d c / (R.d a + R.d b + R.d c))
  have h2 : ∑ a, ∑ b, ∑ c, T a b c * (R.d a / (R.d a + R.d b + R.d c)) =
      ∑ a, ∑ b, ∑ c, g a b c := by
    rw [← triple_cycle g]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp only [g]; rw [← hT a b c]; congr 2; ring
  have h3 : ∑ a, ∑ b, ∑ c, T a b c * (R.d b / (R.d a + R.d b + R.d c)) =
      ∑ a, ∑ b, ∑ c, g a b c := by
    rw [← triple_cycle g, ← triple_cycle (fun a b c => g b c a)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp only [g]; rw [hT c a b]; congr 2; ring
  have hall : ∑ a, ∑ b, ∑ c, g a b c +
      ∑ a, ∑ b, ∑ c, T a b c * (R.d a / (R.d a + R.d b + R.d c)) +
      ∑ a, ∑ b, ∑ c, T a b c * (R.d b / (R.d a + R.d b + R.d c)) = Fintype.card n := by
    rw [← R.sum_tr3]
    simp only [g, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have h : R.d a + R.d b + R.d c ≠ 0 := by linarith [R.d_pos a, R.d_pos b, R.d_pos c]
    simp only [hTdef]
    field_simp; ring
  rw [h2, h3] at hall
  linarith

/-! ### Exponential sums and their Laplace integrals -/

/-- `∫₀^∞ e^{-uλ} du = 1/λ`. -/
lemma integral_exp_term {l : ℝ} (hl : 0 < l) :
    ∫ u in Ioi (0 : ℝ), exp (-(u * l)) = 1 / l := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hl) 0
  simp only [mul_zero, exp_zero] at h
  have hf : (fun u : ℝ => exp (-(u * l))) = fun u => exp (-l * u) := by
    funext u; ring_nf
  rw [hf, h]; field_simp

lemma integrableOn_exp_term {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun u : ℝ => exp (-(u * l))) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) 0
  have hf : (fun u : ℝ => exp (-(u * l))) = fun u => exp (-l * u) := by
    funext u; ring_nf
  rw [hf]; exact h

/-- Integrability and integral of a finite exponential sum. -/
lemma expsum {ι : Type*} (s : Finset ι) (c l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i) :
    IntegrableOn (fun u : ℝ => ∑ i ∈ s, c i * exp (-(u * l i))) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), ∑ i ∈ s, c i * exp (-(u * l i)) = ∑ i ∈ s, c i / l i := by
  have hint : ∀ i ∈ s, IntegrableOn (fun u : ℝ => c i * exp (-(u * l i))) (Ioi 0) :=
    fun i hi => (integrableOn_exp_term (hl i hi)).const_mul (c i)
  refine ⟨integrable_finsetSum s hint, ?_⟩
  rw [integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_const_mul, integral_exp_term (hl i hi)]; ring

/-- Triple sums of exponentials, via the product index. -/
lemma expsum3 (c l : κ → κ → κ → ℝ) (hl : ∀ a b c, 0 < l a b c) :
    IntegrableOn (fun u : ℝ => ∑ a, ∑ b, ∑ e, c a b e * exp (-(u * l a b e))) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), ∑ a, ∑ b, ∑ e, c a b e * exp (-(u * l a b e)) =
        ∑ a, ∑ b, ∑ e, c a b e / l a b e := by
  have h := expsum (Finset.univ : Finset (κ × κ × κ)) (fun t => c t.1 t.2.1 t.2.2)
    (fun t => l t.1 t.2.1 t.2.2) (fun t _ => hl _ _ _)
  simp only [Fintype.sum_prod_type] at h
  exact h

lemma expsum2 (c l : κ → κ → ℝ) (hl : ∀ a b, 0 < l a b) :
    IntegrableOn (fun u : ℝ => ∑ a, ∑ b, c a b * exp (-(u * l a b))) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), ∑ a, ∑ b, c a b * exp (-(u * l a b)) = ∑ a, ∑ b, c a b / l a b := by
  have h := expsum (Finset.univ : Finset (κ × κ)) (fun t => c t.1 t.2) (fun t => l t.1 t.2)
    (fun t _ => hl _ _)
  simp only [Fintype.sum_prod_type] at h
  exact h

/-! ### The matrix curves -/

/-- `X_u = M(e^{-uD}) = ∑ e^{-u d_k} M_k`. -/
noncomputable def X (u : ℝ) : Matrix n n ℂ := ∑ k, ((exp (-(u * R.d k)) : ℝ) : ℂ) • R.M k

/-- `Λ_u = Ψ(D e^{-uD}) = ∑ d_k e^{-u d_k} Ψ_k`. -/
noncomputable def Lam (u : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ∑ k, ((R.d k * exp (-(u * R.d k)) : ℝ) : ℂ) • R.Ψ k

lemma X_herm (u : ℝ) : (R.X u).IsHermitian := by
  unfold Matrix.IsHermitian X
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, R.M_herm, Complex.star_def,
    Complex.conj_ofReal]

lemma Lam_apply (u : ℝ) (A : Matrix n n ℂ) :
    R.Lam u A = ∑ k, ((R.d k * exp (-(u * R.d k)) : ℝ) : ℂ) • R.Ψ k A := by
  simp [Lam, LinearMap.sum_apply]

lemma Lam_pos (u : ℝ) : IsPositiveMap (R.Lam u) := by
  intro A hA
  rw [Lam_apply]
  refine Matrix.posSemidef_sum _ fun k _ => (R.pos k A hA).smul ?_
  exact Complex.zero_le_real.mpr (mul_nonneg (R.d_pos k).le (exp_pos _).le)

lemma Lam_selfAdj (u : ℝ) : IsHSSelfAdjoint (R.Lam u) := by
  intro A C
  rw [Lam_apply, Lam_apply]
  simp only [Matrix.mul_sum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum,
    Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [R.selfAdj k A C]

/-- `R(u) ≥ 0` along the curve. -/
lemma curve_quad (u : ℝ) :
    (((2 : ℂ) • R.X u - R.X u * R.X u - (1 / 2 : ℂ) • 1) * R.Lam u 1).trace.re ≤
      (R.X u * R.Lam u (R.X u)).trace.re :=
  quad_nonneg (R.X_herm u) (R.Lam_pos u) (R.Lam_selfAdj u)

lemma exp_mul3 (u a b c : ℝ) :
    exp (-(u * a)) * exp (-(u * b)) * exp (-(u * c)) = exp (-(u * (a + b + c))) := by
  rw [← exp_add, ← exp_add]; ring_nf

lemma exp_mul2 (u a b : ℝ) :
    exp (-(u * a)) * exp (-(u * b)) = exp (-(u * (a + b))) := by
  rw [← exp_add]; ring_nf

/-- Expansion of `t(X_u Λ_u(X_u))` (times `n`). -/
lemma F_expand (u : ℝ) : (R.X u * R.Lam u (R.X u)).trace.re =
    ∑ a, ∑ b, ∑ c, (R.d b * (R.M a * R.Ψ b (R.M c)).trace.re) *
      exp (-(u * (R.d a + R.d b + R.d c))) := by
  have hL : R.Lam u (R.X u) = ∑ b, ∑ c, ((R.d b * exp (-(u * R.d b)) : ℝ) : ℂ) •
      ((exp (-(u * R.d c)) : ℝ) : ℂ) • R.Ψ b (R.M c) := by
    rw [Lam_apply]; simp only [X, map_sum, map_smul, Finset.smul_sum]
  rw [hL, X, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← exp_mul3]
  simp only [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

omit [DecidableEq n] in
lemma smul_trace_re (r : ℝ) (A : Matrix n n ℂ) :
    ((r : ℂ) • A).trace.re = r * A.trace.re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Expansion of `t((2X − X² − ½)B)` (times `n`). -/
lemma G_expand (u : ℝ) :
    (((2 : ℂ) • R.X u - R.X u * R.X u - (1 / 2 : ℂ) • 1) * R.Lam u 1).trace.re =
      ∑ a, ∑ b, (2 * R.d b * (R.M a * R.M b).trace.re) * exp (-(u * (R.d a + R.d b))) -
      ∑ a, ∑ b, ∑ c, (R.d c * (R.M a * R.M b * R.M c).trace.re) *
        exp (-(u * (R.d a + R.d b + R.d c))) -
      ∑ c, (R.d c * (R.M c).trace.re / 2) * exp (-(u * R.d c)) := by
  set B := R.Lam u 1 with hBdef
  have hB : B = ∑ c, ((R.d c * exp (-(u * R.d c)) : ℝ) : ℂ) • R.M c := by
    rw [hBdef, Lam_apply]; rfl
  have hsplit : (((2 : ℂ) • R.X u - R.X u * R.X u - (1 / 2 : ℂ) • 1) * B).trace.re =
      2 * (R.X u * B).trace.re - (R.X u * R.X u * B).trace.re - B.trace.re / 2 := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re,
      Complex.sub_re, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      smul_trace_re, smul_trace_re]
    ring
  have h1 : (R.X u * B).trace.re =
      ∑ a, ∑ b, (R.d b * (R.M a * R.M b).trace.re) * exp (-(u * (R.d a + R.d b))) := by
    rw [hB, X, Finset.sum_mul_sum]
    simp only [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, smul_trace_re]
    rw [← exp_mul2]
    ring
  have h2 : (R.X u * R.X u * B).trace.re =
      ∑ a, ∑ b, ∑ c, (R.d c * (R.M a * R.M b * R.M c).trace.re) *
        exp (-(u * (R.d a + R.d b + R.d c))) := by
    rw [hB, X, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, smul_trace_re]
    rw [← exp_mul3]
    ring
  have h3 : B.trace.re = ∑ c, R.d c * (R.M c).trace.re * exp (-(u * R.d c)) := by
    rw [hB, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_trace_re]; ring
  rw [hsplit, h1, h2, h3, Finset.mul_sum, Finset.sum_div]
  simp only [Finset.mul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · refine Finset.sum_congr rfl fun c _ => ?_
    ring

/-- The difference `n R(u)` as an explicit exponential sum. -/
noncomputable def Rsum (u : ℝ) : ℝ :=
  (∑ a, ∑ b, ∑ c, (R.d b * (R.M a * R.Ψ b (R.M c)).trace.re) *
      exp (-(u * (R.d a + R.d b + R.d c)))) -
  ((∑ a, ∑ b, (2 * R.d b * (R.M a * R.M b).trace.re) * exp (-(u * (R.d a + R.d b)))) -
    (∑ a, ∑ b, ∑ c, (R.d c * (R.M a * R.M b * R.M c).trace.re) *
      exp (-(u * (R.d a + R.d b + R.d c)))) -
    ∑ c, (R.d c * (R.M c).trace.re / 2) * exp (-(u * R.d c)))

lemma Rsum_nonneg (u : ℝ) : 0 ≤ R.Rsum u := by
  have h := R.curve_quad u
  rw [F_expand, G_expand] at h
  unfold Rsum; linarith

lemma Rsum_continuous : Continuous R.Rsum := by
  unfold Rsum; fun_prop

lemma Rsum_zero_pos : 0 < R.Rsum 0 := by
  -- at `u = 0`, `X₀ = I`, so `n R(0) = ½ tr B₀ = ½ ∑ d_c tr M_c`
  have hX0 : R.X 0 = 1 := by
    simp [X, R.sum_M]
  have h := R.curve_quad 0
  have hF := R.F_expand 0
  have hG := R.G_expand 0
  have hR : R.Rsum 0 = (R.X 0 * R.Lam 0 (R.X 0)).trace.re -
      (((2 : ℂ) • R.X 0 - R.X 0 * R.X 0 - (1 / 2 : ℂ) • 1) * R.Lam 0 1).trace.re := by
    rw [hF, hG]; rfl
  rw [hR, hX0]
  have hB : (R.Lam 0 1).trace.re = ∑ c, R.d c * (R.M c).trace.re := by
    rw [Lam_apply]
    simp only [Matrix.trace_sum, Complex.re_sum, smul_trace_re, zero_mul, neg_zero, exp_zero,
      mul_one]
    rfl
  have hsimp : (1 * R.Lam 0 1).trace.re -
      (((2 : ℂ) • 1 - 1 * 1 - (1 / 2 : ℂ) • 1) * R.Lam 0 1).trace.re =
        (R.Lam 0 1).trace.re / 2 := by
    rw [Matrix.one_mul, Matrix.one_mul]
    have : ((2 : ℂ) • (1 : Matrix n n ℂ) - 1 - (1 / 2 : ℂ) • 1) = ((1 / 2 : ℝ) : ℂ) • 1 := by
      rw [show ((2 : ℂ) • (1 : Matrix n n ℂ) - 1 - (1 / 2 : ℂ) • 1) =
        ((2 : ℂ) - 1 - 1 / 2) • (1 : Matrix n n ℂ) by rw [sub_smul, sub_smul, one_smul]]
      congr 1; push_cast; norm_num
    rw [this, Matrix.smul_mul, Matrix.one_mul, smul_trace_re]
    ring
  rw [hsimp, hB]
  -- some atom has positive trace
  have hsum := R.sum_tr1
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < (R.M k).trace.re := by
    by_contra hcon
    push Not at hcon
    have : ∑ a, (R.M a).trace.re ≤ 0 := Finset.sum_nonpos fun a _ => hcon a (Finset.mem_univ a)
    linarith [(card_pos_n (n := n))]
  have hpos : 0 < ∑ c, R.d c * (R.M c).trace.re :=
    lt_of_lt_of_le (mul_pos (R.d_pos k) hk)
      (Finset.single_le_sum (fun c _ => mul_nonneg (R.d_pos c).le (R.tr1_nonneg c))
        (Finset.mem_univ k))
  linarith

/-- `∫₀^∞ R > 0`. -/
lemma integral_Rsum_pos : 0 < ∫ u in Ioi (0 : ℝ), R.Rsum u := by
  have hcont := R.Rsum_continuous
  have hint : IntegrableOn R.Rsum (Ioi 0) := by
    have h1 := (expsum3 (fun a b c => R.d b * (R.M a * R.Ψ b (R.M c)).trace.re)
      (fun a b c => R.d a + R.d b + R.d c)
      (fun a b c => by linarith [R.d_pos a, R.d_pos b, R.d_pos c])).1
    have h2 := (expsum2 (fun a b => 2 * R.d b * (R.M a * R.M b).trace.re)
      (fun a b => R.d a + R.d b) (fun a b => by linarith [R.d_pos a, R.d_pos b])).1
    have h3 := (expsum3 (fun a b c => R.d c * (R.M a * R.M b * R.M c).trace.re)
      (fun a b c => R.d a + R.d b + R.d c)
      (fun a b c => by linarith [R.d_pos a, R.d_pos b, R.d_pos c])).1
    have h4 := (expsum Finset.univ (fun c => R.d c * (R.M c).trace.re / 2) R.d
      (fun c _ => R.d_pos c)).1
    exact h1.sub ((h2.sub h3).sub h4)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun u => R.Rsum_nonneg u) hint]
  -- the open set `{R > 0}` contains a ball around `0`
  have hopen : IsOpen {u | 0 < R.Rsum u} := isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 R.Rsum_zero_pos
  have hsub : Ioo 0 δ ⊆ Function.support R.Rsum ∩ Ioi 0 := by
    intro u hu
    have : u ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2
    exact ⟨ne_of_gt (hball this), hu.1⟩
  calc (0 : ENNReal) < volume (Ioo (0 : ℝ) δ) := by rw [Real.volume_Ioo]; simp [hδ]
    _ ≤ volume (Function.support R.Rsum ∩ Ioi 0) := measure_mono hsub

/-- `∫₀^∞ n R(u) du = n p(D₂/H) − n/6`. -/
lemma integral_Rsum : ∫ u in Ioi (0 : ℝ), R.Rsum u =
    Fintype.card n * R.middle - Fintype.card n / 6 := by
  obtain ⟨i1, e1⟩ := expsum3 (fun a b c => R.d b * (R.M a * R.Ψ b (R.M c)).trace.re)
    (fun a b c => R.d a + R.d b + R.d c)
    (fun a b c => by linarith [R.d_pos a, R.d_pos b, R.d_pos c])
  obtain ⟨i2, e2⟩ := expsum2 (fun a b => 2 * R.d b * (R.M a * R.M b).trace.re)
    (fun a b => R.d a + R.d b) (fun a b => by linarith [R.d_pos a, R.d_pos b])
  obtain ⟨i3, e3⟩ := expsum3 (fun a b c => R.d c * (R.M a * R.M b * R.M c).trace.re)
    (fun a b c => R.d a + R.d b + R.d c)
    (fun a b c => by linarith [R.d_pos a, R.d_pos b, R.d_pos c])
  obtain ⟨i4, e4⟩ := expsum Finset.univ (fun c => R.d c * (R.M c).trace.re / 2) R.d
    (fun c _ => R.d_pos c)
  unfold Rsum
  have j1 := integral_sub i1 ((i2.sub i3).sub i4)
  have j2 := integral_sub (i2.sub i3) i4
  have j3 := integral_sub i2 i3
  simp only [Pi.sub_apply] at j1 j2 j3
  rw [j1, j2, j3, e1, e2, e3, e4]
  -- evaluate each piece
  have hF : ∑ a, ∑ b, ∑ c, R.d b * (R.M a * R.Ψ b (R.M c)).trace.re /
      (R.d a + R.d b + R.d c) = Fintype.card n * R.middle := by
    unfold middle p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := (card_pos_n (n := n))
    field_simp
  have h2 : ∑ a, ∑ b, 2 * R.d b * (R.M a * R.M b).trace.re / (R.d a + R.d b) =
      Fintype.card n := by
    have h := R.sym2
    have : ∑ a, ∑ b, 2 * R.d b * (R.M a * R.M b).trace.re / (R.d a + R.d b) =
        2 * ∑ a, ∑ b, (R.M a * R.M b).trace.re * (R.d b / (R.d a + R.d b)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [this, h]; ring
  have h3 : ∑ a, ∑ b, ∑ c, R.d c * (R.M a * R.M b * R.M c).trace.re /
      (R.d a + R.d b + R.d c) = Fintype.card n / 3 := by
    rw [← R.sym3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  have h4 : ∑ c, R.d c * (R.M c).trace.re / 2 / R.d c = Fintype.card n / 2 := by
    rw [← R.sum_tr1, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := R.d_pos c
    field_simp
  rw [hF, h2, h3, h4]
  ring

/-- **Lemma 2.2, first claim.** `p(D₂/H) > 1/6`. -/
theorem resolvent_middle : 1 / 6 < R.middle := by
  have h := R.integral_Rsum_pos
  rw [R.integral_Rsum] at h
  have hn := (card_pos_n (n := n))
  have : 0 < (Fintype.card n : ℝ) * (R.middle - 1 / 6) := by linarith
  have := (pos_iff_pos_of_mul_pos this).mp hn
  linarith

/-- `p(1) = 1`. -/
lemma p_total : ∑ a, ∑ b, ∑ c, R.p a b c = 1 := by
  have h1 : ∀ a b, ∑ c, (R.M a * R.Ψ b (R.M c)).trace.re = (R.M a * R.Ψ b 1).trace.re :=
    fun a b => by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← map_sum, R.sum_M]
  have h2 : ∀ a, ∑ b, (R.M a * R.Ψ b 1).trace.re = (R.M a).trace.re := fun a => by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    rw [show ∑ b, R.Ψ b 1 = 1 from R.unital, Matrix.mul_one]
  unfold p
  simp_rw [← Finset.sum_div, h1, h2, R.sum_tr1]
  have := card_pos_n (n := n)
  field_simp

/-- Relabeling `a ↔ c` in a triple sum. -/
lemma triple_swap13 (g : κ → κ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, g c b a = ∑ a, ∑ b, ∑ c, g a b c :=
  calc ∑ a, ∑ b, ∑ c, g c b a = ∑ b, ∑ a, ∑ c, g c b a := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, g c b a := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, g c b a := Finset.sum_comm

/-- **Lemma 2.2, second claim.** `p((D₂+D₃)/H) = ½(1 + p(D₂/H)) > 7/12`. -/
theorem resolvent_outer : R.outer = (1 + R.middle) / 2 ∧ 7 / 12 < R.outer := by
  set H : κ → κ → κ → ℝ := fun a b c => R.d a + R.d b + R.d c
  have hH : ∀ a b c, H a b c ≠ 0 := fun a b c => by
    simp only [H]; linarith [R.d_pos a, R.d_pos b, R.d_pos c]
  -- reversal: `∑ p d_c/H = ∑ p d_a/H`
  have hrev : ∑ a, ∑ b, ∑ c, R.p a b c * (R.d c / H a b c) =
      ∑ a, ∑ b, ∑ c, R.p a b c * (R.d a / H a b c) := by
    rw [← triple_swap13 (fun a b c => R.p a b c * (R.d c / H a b c))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [R.p_reverse c b a, show H c b a = H a b c by simp only [H]; ring]
  have htot : ∑ a, ∑ b, ∑ c, R.p a b c * (R.d a / H a b c) + R.middle +
      ∑ a, ∑ b, ∑ c, R.p a b c * (R.d c / H a b c) = 1 := by
    rw [← R.p_total]
    unfold middle
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have := hH a b c
    simp only [H] at this ⊢
    field_simp
  have hout : R.outer = R.middle + ∑ a, ∑ b, ∑ c, R.p a b c * (R.d c / H a b c) := by
    unfold outer middle
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp only [H]; ring
  have hmid := R.resolvent_middle
  constructor <;> linarith

end ResolventData

end Papers.LowTotalDegree
