module

public import Papers.LowTotalDegree.ShortList
public import Papers.LowTotalDegree.Stability
public import Papers.LowTotalDegree.Constants
import Mathlib.Tactic

/-!
# The setting of the operator theorem (`label-free-final`, Section 1, `th:main`)

Source: revised `label-free-final.tex`, Section 1 ("The operator theorem") and Appendix A.1.

The matrices `B_i = B_i^* = B_i^{-1}` on `ℂ^D` are sampled from a probability law `ν` on a finite
index set `ι` (a finitely supported law; this is the case used by `tensor-stability`, whose
questions range over a finite code). We use the normalized trace `τ = tr/D`,
`U(X) = E_i B_i X B_i`, `L = (id − U)/2` and the energy
`𝓔(W) = ∑_a ⟨W_a, L W_a⟩ = ¼ E_i ∑_a ‖[B_i, W_a]‖₂²`.

## Main results

* `hs`, `sqrt_lhs_add_le` — Hilbert–Schmidt norms of lists, and the triangle inequality for the
  direct-sum norm.
* `Setup`, `Setup.energy`, `Setup.energy_eq` — the two expressions of `𝓔` agree.
* `Setup.Rob` — hypothesis `(eq:rob)` for short admissible Hermitian lists.
* `Setup.rob_all` — **Lemma A.1 applied**: `(eq:rob)` extends to every admissible list.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset
open scoped ComplexOrder

/-! ### Hilbert–Schmidt norms of lists -/

section HS

variable {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]

/-- The unnormalized squared Hilbert–Schmidt norm `∑ |X_{ij}|²`. -/
noncomputable def hs (X : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)

/-- The squared direct-sum norm `∑_k ‖W_k‖²_HS` of a list. -/
noncomputable def lhs (W : κ → Matrix m n ℂ) : ℝ := ∑ k, hs (W k)

lemma hs_nonneg (X : Matrix m n ℂ) : 0 ≤ hs X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma lhs_nonneg (W : κ → Matrix m n ℂ) : 0 ≤ lhs W := sum_nonneg fun _ _ => hs_nonneg _

lemma hs_eq_trace (X : Matrix m n ℂ) : (hs X : ℂ) = (Xᴴ * X).trace := by
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, RCLike.star_def]
  rw [Finset.sum_comm]

lemma hs_eq_trace_re (X : Matrix m n ℂ) : hs X = (Xᴴ * X).trace.re := by
  rw [← hs_eq_trace, Complex.ofReal_re]

lemma hs_conjTranspose (X : Matrix m n ℂ) : hs Xᴴ = hs X := by
  simp only [hs, conjTranspose_apply, RCLike.star_def, Complex.normSq_conj]
  rw [Finset.sum_comm]

lemma hs_neg (X : Matrix m n ℂ) : hs (-X) = hs X := by
  simp [hs]

lemma hs_smul (c : ℂ) (X : Matrix m n ℂ) : hs (c • X) = Complex.normSq c * hs X := by
  simp only [hs, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

/-- The vector of all entries of a list. -/
noncomputable def lvec (W : κ → Matrix m n ℂ) : EuclideanSpace ℂ (κ × m × n) :=
  WithLp.toLp 2 fun x => W x.1 x.2.1 x.2.2

lemma norm_lvec_sq (W : κ → Matrix m n ℂ) : ‖lvec W‖ ^ 2 = lhs W := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [lvec, lhs, hs, Fintype.sum_prod_type, Complex.normSq_eq_norm_sq]

omit [Fintype m] [Fintype n] [Fintype κ] in
lemma lvec_add (W W' : κ → Matrix m n ℂ) : lvec (W + W') = lvec W + lvec W' := rfl

omit [Fintype m] [Fintype n] [Fintype κ] in
lemma lvec_sub (W W' : κ → Matrix m n ℂ) : lvec (W - W') = lvec W - lvec W' := rfl

lemma sqrt_lhs (W : κ → Matrix m n ℂ) : √(lhs W) = ‖lvec W‖ := by
  rw [← norm_lvec_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **The triangle inequality for the direct-sum norm.** -/
lemma sqrt_lhs_add_le (W W' : κ → Matrix m n ℂ) :
    √(lhs (W + W')) ≤ √(lhs W) + √(lhs W') := by
  rw [sqrt_lhs, sqrt_lhs, sqrt_lhs, lvec_add]
  exact norm_add_le _ _

lemma sqrt_lhs_sub_le (W W' : κ → Matrix m n ℂ) :
    √(lhs (W - W')) ≤ √(lhs W) + √(lhs W') := by
  rw [sqrt_lhs, sqrt_lhs, sqrt_lhs, lvec_sub]
  exact norm_sub_le _ _

/-- `|Re ∑_k tr(V_k^* W_k)| ≤ ‖V‖ ‖W‖` (Cauchy–Schwarz for lists). -/
lemma abs_re_inner_le (V W : κ → Matrix m n ℂ) :
    |(∑ k, ((V k)ᴴ * W k).trace).re| ≤ √(lhs V) * √(lhs W) := by
  have h : (∑ k, ((V k)ᴴ * W k).trace) = inner ℂ (lvec V) (lvec W) := by
    simp only [lvec, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [h, sqrt_lhs, sqrt_lhs]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

end HS

/-! ### The setting -/

/-- Binary observables `B_i = B_i^* = B_i^{-1}` sampled from a probability law `ν` on a finite
index set. -/
structure Setup (d ι : Type*) [Fintype d] [DecidableEq d] [Fintype ι] where
  ν : ι → ℝ
  ν_nonneg : ∀ i, 0 ≤ ν i
  ν_sum : ∑ i, ν i = 1
  B : ι → Matrix d d ℂ
  B_herm : ∀ i, (B i).IsHermitian
  B_sq : ∀ i, B i * B i = 1

namespace Setup

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (S : Setup d ι)

/-- `U(X) = E_i B_i X B_i`. -/
noncomputable def U : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := ∑ i, (S.ν i : ℂ) • (S.B i * X * S.B i)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm (S.ν _ : ℂ) c, Finset.smul_sum,
      RingHom.id_apply]

/-- `L = (id − U)/2`. -/
noncomputable def L : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := (1 / 2 : ℂ) • (LinearMap.id - S.U)

lemma U_apply (X : Matrix d d ℂ) : S.U X = ∑ i, (S.ν i : ℂ) • (S.B i * X * S.B i) := rfl

lemma L_apply (X : Matrix d d ℂ) : S.L X = (1 / 2 : ℂ) • (X - S.U X) := rfl

lemma Bstar (i : ι) : (S.B i)ᴴ = S.B i := (S.B_herm i).eq

lemma U_herm {X : Matrix d d ℂ} (hX : X.IsHermitian) : (S.U X).IsHermitian := by
  rw [U_apply]
  unfold IsHermitian
  rw [conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  have : (S.B i * X * S.B i).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, S.Bstar, hX.eq, Matrix.mul_assoc]
  rw [conjTranspose_smul, this.eq, Complex.star_def, Complex.conj_ofReal]

lemma L_herm {X : Matrix d d ℂ} (hX : X.IsHermitian) : (S.L X).IsHermitian := by
  rw [L_apply, IsHermitian, conjTranspose_smul, conjTranspose_sub, hX.eq, (S.U_herm hX).eq]
  congr 1
  simp

/-- `D = dim`. -/
noncomputable abbrev Dm : ℝ := Fintype.card d

/-- **The energy** `𝓔(W) = ¼ E_i ∑_a ‖[B_i, W_a]‖₂²` (normalized trace). -/
noncomputable def energy {κ : Type*} [Fintype κ] (W : κ → Matrix d d ℂ) : ℝ :=
  (1 / 4) * ∑ i, S.ν i * (lhs (fun a => S.B i * W a - W a * S.B i) / Fintype.card d)

/-- `‖LW‖₂²` summed over the list. -/
noncomputable def lnormL {κ : Type*} [Fintype κ] (W : κ → Matrix d d ℂ) : ℝ :=
  lhs (fun a => S.L (W a)) / Fintype.card d

lemma energy_nonneg {κ : Type*} [Fintype κ] (W : κ → Matrix d d ℂ) : 0 ≤ S.energy W := by
  unfold energy
  exact mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
    mul_nonneg (S.ν_nonneg i) (div_nonneg (lhs_nonneg _) (Nat.cast_nonneg _)))

/-- `‖[B, X]‖² = 2 tr(X^*X) − 2 Re tr(X^* B X B)`. -/
lemma hs_comm (i : ι) (X : Matrix d d ℂ) :
    hs (S.B i * X - X * S.B i) =
      2 * (Xᴴ * X).trace.re - 2 * (Xᴴ * (S.B i * X * S.B i)).trace.re := by
  rw [hs_eq_trace_re]
  have hB := S.B_sq i
  have hBs := S.Bstar i
  simp only [conjTranspose_sub, conjTranspose_mul, hBs, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, Complex.sub_re]
  have e1 : (Xᴴ * S.B i * (S.B i * X)).trace = (Xᴴ * X).trace := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S.B i), hB, Matrix.one_mul]
  have e2 : (S.B i * Xᴴ * (X * S.B i)).trace = (Xᴴ * X).trace := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc, hB, Matrix.mul_one]
  have e3 : (Xᴴ * S.B i * (X * S.B i)).trace = (Xᴴ * (S.B i * X * S.B i)).trace := by
    simp only [Matrix.mul_assoc]
  have e4 : (S.B i * Xᴴ * (S.B i * X)).trace = (Xᴴ * (S.B i * X * S.B i)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [e1, e2, e3, e4]
  ring

/-- `Re ⟨X, LX⟩`, unnormalized. -/
lemma re_inner_L (X : Matrix d d ℂ) :
    (Xᴴ * S.L X).trace.re =
      (1 / 2) * ((Xᴴ * X).trace.re -
        ∑ i, S.ν i * (Xᴴ * (S.B i * X * S.B i)).trace.re) := by
  rw [L_apply, U_apply, Matrix.mul_smul, Matrix.mul_sub, trace_smul, trace_sub, Matrix.mul_sum,
    trace_sum]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.sub_re,
    Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.im_sum,
    Complex.sub_im]
  norm_num

/-- **The two expressions of the energy agree**: `𝓔(W) = ∑_a Re⟨W_a, L W_a⟩` (normalized). -/
lemma energy_eq {κ : Type*} [Fintype κ] (W : κ → Matrix d d ℂ) :
    S.energy W = (∑ a, ((W a)ᴴ * S.L (W a)).trace.re) / Fintype.card d := by
  unfold energy lhs
  simp only [hs_comm, re_inner_L]
  set x : κ → ℝ := fun a => ((W a)ᴴ * W a).trace.re
  set y : ι → κ → ℝ := fun i a => ((W a)ᴴ * (S.B i * W a * S.B i)).trace.re
  change 1 / 4 * ∑ i, S.ν i * ((∑ a, (2 * x a - 2 * y i a)) / (Fintype.card d : ℝ)) =
    (∑ a, 1 / 2 * (x a - ∑ i, S.ν i * y i a)) / (Fintype.card d : ℝ)
  have hν := S.ν_sum
  have h1 : ∑ i, S.ν i * (∑ a, (2 * x a - 2 * y i a)) =
      2 * ∑ a, (x a - ∑ i, S.ν i * y i a) := by
    simp only [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    rw [Finset.sum_comm (f := fun i a => S.ν i * (2 * x a)),
      Finset.sum_comm (f := fun i a => S.ν i * (2 * y i a))]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hν]; ring
    · refine sum_congr rfl fun a _ => ?_
      exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, S.ν i * ((∑ a, (2 * x a - 2 * y i a)) / (Fintype.card d : ℝ)) =
      (∑ i, S.ν i * (∑ a, (2 * x a - 2 * y i a))) / (Fintype.card d : ℝ) := by
    rw [Finset.sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [h2, h1, ← Finset.mul_sum]
  ring

/-- A list is admissible if `∑ W_a^* W_a ⪯ I` and `∑ W_a W_a^* ⪯ I`. -/
def Adm {κ : Type*} [Fintype κ] {m : Type*} [Fintype m] [DecidableEq m]
    (W : κ → Matrix m m ℂ) : Prop :=
  (1 - ∑ a, (W a)ᴴ * W a).PosSemidef ∧ (1 - ∑ a, W a * (W a)ᴴ).PosSemidef

/-- **Hypothesis `(eq:rob)`** with constants `A`, `ε`, `ζ`, for independent samples `i, j` and
every admissible Hermitian list `W` of length `k` with `k(k+1)/2 ≤ D²`. -/
structure Rob (A ε ζ : ℝ) : Prop where
  comm : ∑ i, ∑ j, S.ν i * S.ν j *
    (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d) ≤ ε
  list : ∀ (k : ℕ) (W : Fin k → Matrix d d ℂ), (∀ a, (W a).IsHermitian) →
    Nat.choose (k + 1) 2 ≤ Fintype.card d ^ 2 → (1 - ∑ a, W a * W a).PosSemidef →
    S.energy W ≤ A * S.lnormL W + ζ

lemma energy_sub_eq {κ : Type*} [Fintype κ] (A : ℝ) (W : κ → Matrix d d ℂ) :
    S.energy W - A * S.lnormL W = (∑ a, qL S.L A (W a)) / Fintype.card d := by
  rw [energy_eq, lnormL, lhs]
  simp only [qL, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_eq_trace_re, sub_div,
    mul_div_assoc]

/-- **Lemma A.1 applied: `(eq:rob)` holds for every admissible list.** -/
theorem Rob.all {A ε ζ : ℝ} (h : S.Rob A ε ζ) {κ : Type*} [Fintype κ] (W : κ → Matrix d d ℂ)
    (hW : Adm W) : S.energy W ≤ A * S.lnormL W + ζ := by
  classical
  -- reindex by `Fin m`
  set e := Fintype.equivFin κ
  set W' : Fin (Fintype.card κ) → Matrix d d ℂ := fun a => W (e.symm a)
  have hsum : ∀ f : κ → ℝ, ∑ a, f a = ∑ a, f (e.symm a) := fun f =>
    (Equiv.sum_comp e.symm f).symm
  obtain ⟨k, H, hH, hk, hsq, hq⟩ :=
    short_hermitian_list S.L (fun X hX => S.L_herm hX) A W'
  have hadm : (1 - ∑ j, H j * H j).PosSemidef := by
    rw [hsq]
    have h1 : ∑ a, ((W' a)ᴴ * W' a + W' a * (W' a)ᴴ) =
        ∑ a, (W a)ᴴ * W a + ∑ a, W a * (W a)ᴴ := by
      rw [Finset.sum_add_distrib]
      congr 1
      · exact (Equiv.sum_comp e.symm (fun a => (W a)ᴴ * W a))
      · exact (Equiv.sum_comp e.symm (fun a => W a * (W a)ᴴ))
    rw [h1]
    have e2 : (1 : Matrix d d ℂ) - (1 / 2 : ℂ) • (∑ a, (W a)ᴴ * W a + ∑ a, W a * (W a)ᴴ) =
        (1 / 2 : ℂ) • ((1 - ∑ a, (W a)ᴴ * W a) + (1 - ∑ a, W a * (W a)ᴴ)) := by
      module
    rw [e2]
    refine (hW.1.add hW.2).smul ?_
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hH' := h.list k H hH hk hadm
  have h1 := S.energy_sub_eq A W
  have h2 := S.energy_sub_eq A H
  have hD : (0 : ℝ) < Fintype.card d ∨ Fintype.card d = 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card d) with h0 | h0
    · right; exact h0
    · left; exact_mod_cast h0
  have hsW : ∑ a, qL S.L A (W a) = ∑ a, qL S.L A (W' a) := hsum _
  have key : S.energy W - A * S.lnormL W ≤ S.energy H - A * S.lnormL H := by
    rw [h1, h2, hsW]
    exact div_le_div_of_nonneg_right hq (Nat.cast_nonneg _)
  linarith

end Setup

end Papers.LowTotalDegree.Joint
