module

public import Papers.LowTotalDegree.JointBasic
import Mathlib.Tactic

/-!
# Spectral calculus for Hermitian matrices

Helpers for `label-free-final`, Sections 3–5: an orthonormal eigenbasis `e_k` of a Hermitian
matrix, the functional calculus `g(X) = ∑_k g(x_k) e_k e_k^*`, the square root, and the
Hilbert–Schmidt norm of a commutator in an eigenbasis,
`‖[M, g(X)]‖² = ∑_{j,k} |⟨e_k, M e_j⟩|² (g(x_j) − g(x_k))²`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ### Small facts about positive matrices -/

section PSD

variable {m : Type*} [Fintype m]

/-- The quadratic form of a sum of atoms. -/
lemma qf_gram {κ : Type*} [Fintype κ] (b : κ → m → ℂ) (v : m → ℂ) :
    star v ⬝ᵥ ((∑ k, vecMulVec (b k) (star (b k))) *ᵥ v) =
      ∑ k, (Complex.normSq (ip (b k) v) : ℂ) := by
  simp only [sum_mulVec, dotProduct_sum, qf_vecMulVec']

/-- `tr(X ∑ b b^*) = ∑ ⟨b, X b⟩`. -/
lemma trace_mul_gram {κ : Type*} [Fintype κ] (X : Matrix m m ℂ) (b : κ → m → ℂ) :
    (X * ∑ k, vecMulVec (b k) (star (b k))).trace = ∑ k, star (b k) ⬝ᵥ (X *ᵥ b k) := by
  rw [Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_mul_comm, ← dotProduct_eq_trace]

lemma rsmul (r : ℝ) (M : Matrix m m ℂ) : r • M = (r : ℂ) • M := by
  ext; simp [Complex.real_smul]

lemma qf_conjTranspose (Y : Matrix m m ℂ) (v : m → ℂ) :
    star v ⬝ᵥ (Yᴴ *ᵥ v) = star (star v ⬝ᵥ (Y *ᵥ v)) := by
  simp only [dotProduct, mulVec, conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma nsq_mulVec' {k : Type*} [Fintype k] (Y : Matrix k m ℂ) (v : m → ℂ) :
    (nsq (Y *ᵥ v) : ℂ) = star v ⬝ᵥ ((Yᴴ * Y) *ᵥ v) := by
  rw [nsq_eq, ip, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- `X ⪯ Y` and `R ⪰ 0` give `Re tr(RX) ≤ Re tr(RY)`. -/
lemma re_trace_mul_mono {R X Y : Matrix m m ℂ} (hR : R.PosSemidef) (h : (Y - X).PosSemidef) :
    (R * X).trace.re ≤ (R * Y).trace.re := by
  have := trace_mul_nonneg hR h
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at this
  linarith

/-- `X ⪯ Y` gives `M X M^* ⪯ M Y M^*`. -/
lemma conj_le {X Y : Matrix m m ℂ} {k : Type*} [Fintype k] (M : Matrix k m ℂ)
    (h : (Y - X).PosSemidef) : (M * Y * Mᴴ - M * X * Mᴴ).PosSemidef := by
  have := h.mul_mul_conjTranspose_same M
  rwa [Matrix.mul_sub, Matrix.sub_mul] at this

lemma hs_eq_trace_re' {k : Type*} [Fintype k] (X : Matrix m k ℂ) :
    hs X = (X * Xᴴ).trace.re := by
  rw [← hs_conjTranspose, hs_eq_trace_re, conjTranspose_conjTranspose]

lemma re_trace_mul_mono' {R X Y : Matrix m m ℂ} (hR : R.PosSemidef) (h : (Y - X).PosSemidef) :
    (X * R).trace.re ≤ (Y * R).trace.re := by
  rw [Matrix.trace_mul_comm X, Matrix.trace_mul_comm Y]
  exact re_trace_mul_mono hR h

/-- `‖Y X‖² ≤ ‖X‖²` when `Y^*Y ⪯ I`. -/
lemma hs_mul_left_le [DecidableEq m] {k : Type*} [Fintype k] {Y : Matrix m m ℂ}
    (hY : (1 - Yᴴ * Y).PosSemidef) (X : Matrix m k ℂ) : hs (Y * X) ≤ hs X := by
  have e1 : hs (Y * X) = (Yᴴ * Y * (X * Xᴴ)).trace.re := by
    rw [hs_eq_trace_re]
    congr 1
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have e2 : hs X = (1 * (X * Xᴴ)).trace.re := by rw [Matrix.one_mul, hs_eq_trace_re']
  rw [e1, e2]
  exact re_trace_mul_mono' (posSemidef_self_mul_conjTranspose X) hY

/-- `‖X Y‖² ≤ ‖X‖²` when `Y Y^* ⪯ I`. -/
lemma hs_mul_right_le [DecidableEq m] {k : Type*} [Fintype k] {Y : Matrix m m ℂ}
    (hY : (1 - Y * Yᴴ).PosSemidef) (X : Matrix k m ℂ) : hs (X * Y) ≤ hs X := by
  rw [← hs_conjTranspose, conjTranspose_mul, ← hs_conjTranspose X]
  exact hs_mul_left_le (by rwa [conjTranspose_conjTranspose]) _

/-- `∑_a ‖X W_a‖² ≤ ‖X‖²` when `∑_a W_a W_a^* ⪯ I`. -/
lemma sum_hs_mul_left_le [DecidableEq m] {k κ : Type*} [Fintype k] [Fintype κ]
    {W : κ → Matrix m m ℂ} (hW : (1 - ∑ a, W a * (W a)ᴴ).PosSemidef) (X : Matrix k m ℂ) :
    ∑ a, hs (X * W a) ≤ hs X := by
  have e1 : ∀ a, hs (X * W a) = (W a * (W a)ᴴ * (Xᴴ * X)).trace.re := fun a => by
    rw [hs_eq_trace_re']
    congr 1
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [e1]
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul]
  have := re_trace_mul_mono' (posSemidef_conjTranspose_mul_self X) hW
  rwa [Matrix.one_mul, ← hs_eq_trace_re] at this

/-- `∑_a ‖W_a X‖² ≤ ‖X‖²` when `∑_a W_a^* W_a ⪯ I`. -/
lemma sum_hs_mul_right_le [DecidableEq m] {k κ : Type*} [Fintype k] [Fintype κ]
    {W : κ → Matrix m m ℂ} (hW : (1 - ∑ a, (W a)ᴴ * W a).PosSemidef) (X : Matrix m k ℂ) :
    ∑ a, hs (W a * X) ≤ hs X := by
  have := sum_hs_mul_left_le (W := fun a => (W a)ᴴ) (by simpa using hW) Xᴴ
  simpa only [← conjTranspose_mul, hs_conjTranspose] using this

/-- Squared norm inequality `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²`. -/
lemma hs_add_le {k l : Type*} [Fintype k] [Fintype l] (X Y : Matrix k l ℂ) :
    hs (X + Y) ≤ 2 * hs X + 2 * hs Y := by
  unfold hs
  simp only [Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h1 := Complex.normSq_add (X i j) (Y i j)
  have h2 := Complex.normSq_sub (X i j) (Y i j)
  nlinarith [Complex.normSq_nonneg (X i j - Y i j)]

lemma nsq_add_le (x y : m → ℂ) : nsq (x + y) ≤ 2 * nsq x + 2 * nsq y := by
  unfold nsq
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h1 := Complex.normSq_add (x i) (y i)
  have h2 := Complex.normSq_sub (x i) (y i)
  nlinarith [Complex.normSq_nonneg (x i - y i)]

/-- **Jensen for squared norms**: `‖∑ w_j x_j‖² ≤ ∑ w_j ‖x_j‖²` for weights summing to one. -/
lemma normSq_wsum_le {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (z : κ → ℂ) :
    Complex.normSq (∑ j, (w j : ℂ) * z j) ≤ ∑ j, w j * Complex.normSq (z j) := by
  rw [Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ j, (w j : ℂ) * z j‖ ≤ ∑ j, w j * ‖z j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j)]
  have h2 : (∑ j, w j * ‖z j‖) ^ 2 ≤ ∑ j, w j * ‖z j‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => √(w j)) (fun j => √(w j) * ‖z j‖)
    have e1 : ∀ j, √(w j) * (√(w j) * ‖z j‖) = w j * ‖z j‖ := fun j => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw j)]
    have e2 : ∀ j, √(w j) ^ 2 = w j := fun j => Real.sq_sqrt (hw j)
    have e3 : ∀ j, (√(w j) * ‖z j‖) ^ 2 = w j * ‖z j‖ ^ 2 := fun j => by
      rw [mul_pow, Real.sq_sqrt (hw j)]
    simp only [e1, e2, e3, hw1, one_mul] at this
    exact this
  calc ‖∑ j, (w j : ℂ) * z j‖ ^ 2 ≤ (∑ j, w j * ‖z j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = ∑ j, w j * Complex.normSq (z j) := by simp only [Complex.normSq_eq_norm_sq]

/-- Jensen for the square root: `∑ w_j √x_j ≤ √(∑ w_j x_j)`. -/
lemma wsum_sqrt_le {κ : Type*} [Fintype κ] (w x : κ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (hx : ∀ j, 0 ≤ x j) :
    ∑ j, w j * √(x j) ≤ √(∑ j, w j * x j) := by
  have := Real.sum_sqrt_mul_sqrt_le univ (f := w) (g := fun j => w j * x j) hw
    (fun j => mul_nonneg (hw j) (hx j))
  rw [hw1, Real.sqrt_one, one_mul] at this
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) this
  rw [Real.sqrt_mul (hw j), ← mul_assoc, Real.mul_self_sqrt (hw j)]

end PSD

/-! ### The eigenbasis -/

namespace Spec

variable {m : Type*} [Fintype m] [DecidableEq m] {X : Matrix m m ℂ} (hX : X.IsHermitian)

/-- The eigenvector matrix. -/
noncomputable def U : Matrix m m ℂ := (hX.eigenvectorUnitary : Matrix m m ℂ)

/-- The `k`-th eigenvector. -/
noncomputable def e (k : m) : m → ℂ := fun i => U hX i k

/-- The `k`-th eigenvalue. -/
noncomputable def ev (k : m) : ℝ := hX.eigenvalues k

lemma U_mul_star : U hX * (U hX)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

lemma star_mul_U : (U hX)ᴴ * U hX = 1 := by
  rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

/-- `∑_k e_k e_k^* = I`. -/
lemma sum_proj : ∑ k, vecMulVec (e hX k) (star (e hX k)) = 1 := by
  rw [← U_mul_star hX]
  ext a b
  simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, e, conjTranspose_apply]

/-- `⟨e_j, e_k⟩ = δ_{jk}`. -/
lemma orth (j k : m) : star (e hX j) ⬝ᵥ e hX k = if j = k then 1 else 0 := by
  have := congrArg (fun M : Matrix m m ℂ => M j k) (star_mul_U hX)
  simp only [Matrix.mul_apply, conjTranspose_apply] at this
  change _ = (1 : Matrix m m ℂ) j k at this
  rw [Matrix.one_apply] at this
  rw [← this]
  simp [dotProduct, e]

lemma e_eq (k : m) : e hX k = ⇑(hX.eigenvectorBasis k) := by
  ext i; simp [e, U]

lemma mulVec_e (k : m) : X *ᵥ e hX k = (ev hX k : ℂ) • e hX k := by
  rw [e_eq, hX.mulVec_eigenvectorBasis, ev, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

lemma proj_mul_proj (j k : m) :
    vecMulVec (e hX j) (star (e hX j)) * vecMulVec (e hX k) (star (e hX k)) =
      if j = k then vecMulVec (e hX k) (star (e hX k)) else 0 := by
  rw [mul_vecMulVec, vecMulVec_mulVec, orth]
  split_ifs with h
  · subst h; simp
  · simp

/-- The functional calculus `g(X) = ∑_k g(x_k) e_k e_k^*`. -/
noncomputable def fc (g : ℝ → ℝ) : Matrix m m ℂ :=
  ∑ k, (g (ev hX k) : ℂ) • vecMulVec (e hX k) (star (e hX k))

lemma fc_mulVec_e (g : ℝ → ℝ) (k : m) : fc hX g *ᵥ e hX k = (g (ev hX k) : ℂ) • e hX k := by
  simp only [fc, sum_mulVec, smul_mulVec, vecMulVec_mulVec, orth]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- **The spectral theorem**: `X = ∑_k x_k e_k e_k^*`. -/
lemma fc_id : fc hX id = X := by
  conv_rhs => rw [← Matrix.mul_one X, ← sum_proj hX, Matrix.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_vecMulVec, mulVec_e, smul_vecMulVec]
  rfl

lemma fc_id' : fc hX (fun x => x) = X := fc_id hX

lemma fc_congr {g h : ℝ → ℝ} (hgh : ∀ k, g (ev hX k) = h (ev hX k)) : fc hX g = fc hX h := by
  simp only [fc, hgh]

lemma fc_one : fc hX (fun _ => 1) = 1 := by
  simp only [fc, Complex.ofReal_one, one_smul, sum_proj]

lemma fc_add (g h : ℝ → ℝ) : fc hX (fun x => g x + h x) = fc hX g + fc hX h := by
  simp only [fc, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

lemma fc_sub (g h : ℝ → ℝ) : fc hX (fun x => g x - h x) = fc hX g - fc hX h := by
  simp only [fc, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

lemma fc_smul (c : ℝ) (g : ℝ → ℝ) : fc hX (fun x => c * g x) = (c : ℂ) • fc hX g := by
  simp only [fc, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

lemma fc_mul (g h : ℝ → ℝ) : fc hX g * fc hX h = fc hX (fun x => g x * h x) := by
  simp only [fc, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, proj_mul_proj]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by simp only [hk, ↓reduceIte, smul_zero])
    (by simp)]
  simp only [↓reduceIte, Complex.ofReal_mul]

lemma fc_herm (g : ℝ → ℝ) : (fc hX g).IsHermitian := by
  unfold IsHermitian fc
  rw [conjTranspose_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, Complex.star_def,
    Complex.conj_ofReal]

lemma fc_psd {g : ℝ → ℝ} (hg : ∀ k, 0 ≤ g (ev hX k)) : (fc hX g).PosSemidef := by
  unfold fc
  refine posSemidef_sum _ fun k _ => (posSemidef_vecMulVec_self_star _).smul ?_
  exact_mod_cast hg k

/-- `x_k = ⟨e_k, X e_k⟩`. -/
lemma ev_eq (k : m) : (ev hX k : ℂ) = star (e hX k) ⬝ᵥ (X *ᵥ e hX k) := by
  rw [mulVec_e, dotProduct_smul, orth]; simp

lemma ev_nonneg (hP : X.PosSemidef) (k : m) : 0 ≤ ev hX k := by
  have := hP.dotProduct_mulVec_nonneg (e hX k)
  rw [← ev_eq] at this
  exact_mod_cast this

lemma ev_le {c : ℝ} (h : ((c : ℂ) • 1 - X).PosSemidef) (k : m) : ev hX k ≤ c := by
  have := h.dotProduct_mulVec_nonneg (e hX k)
  rw [sub_mulVec, dotProduct_sub, ← ev_eq, smul_mulVec, one_mulVec, dotProduct_smul,
    orth] at this
  simp only [ite_true, smul_eq_mul, mul_one] at this
  have := (Complex.nonneg_iff.mp this).1
  simp only [Complex.sub_re, Complex.ofReal_re] at this
  linarith

lemma ev_ge {c : ℝ} (h : (X - (c : ℂ) • 1).PosSemidef) (k : m) : c ≤ ev hX k := by
  have := h.dotProduct_mulVec_nonneg (e hX k)
  rw [sub_mulVec, dotProduct_sub, ← ev_eq, smul_mulVec, one_mulVec, dotProduct_smul,
    orth] at this
  simp only [ite_true, smul_eq_mul, mul_one] at this
  have := (Complex.nonneg_iff.mp this).1
  simp only [Complex.sub_re, Complex.ofReal_re] at this
  linarith

include hX in
/-- `0 ⪯ X ⪯ c` gives `X² ⪯ c X`. -/
lemma sq_le_smul (hP : X.PosSemidef) {c : ℝ} (h : ((c : ℂ) • 1 - X).PosSemidef) :
    ((c : ℂ) • X - X * X).PosSemidef := by
  have e1 : (c : ℂ) • X - X * X = fc hX (fun x => c * x - x * x) := by
    rw [fc_sub, fc_smul]
    have h2 : fc hX (fun x => x * x) = fc hX (fun x => x) * fc hX (fun x => x) :=
      (fc_mul hX _ _).symm
    rw [h2, fc_id']
  rw [e1]
  refine fc_psd hX fun k => ?_
  have h1 := ev_nonneg hX hP k
  have h2 := ev_le hX h k
  nlinarith

/-- The square root `√X = ∑_k √x_k e_k e_k^*`. -/
noncomputable def sqrtM : Matrix m m ℂ := fc hX Real.sqrt

lemma sqrtM_mul_self (hP : X.PosSemidef) : sqrtM hX * sqrtM hX = X := by
  rw [sqrtM, fc_mul]
  conv_rhs => rw [← fc_id hX]
  exact fc_congr hX fun k => Real.mul_self_sqrt (ev_nonneg hX hP k)

lemma sqrtM_herm : (sqrtM hX).IsHermitian := fc_herm hX _

lemma sqrtM_psd : (sqrtM hX).PosSemidef := fc_psd hX fun _ => Real.sqrt_nonneg _

/-- `‖w‖² = ∑_k |⟨e_k, w⟩|²` (Parseval). -/
lemma nsq_eq_sum (w : m → ℂ) : nsq w = ∑ k, Complex.normSq (ip (e hX k) w) := by
  have h := qf_gram (fun k => e hX k) w
  rw [sum_proj, one_mulVec, show star w ⬝ᵥ w = ip w w from rfl, ← nsq_eq] at h
  exact_mod_cast h

/-- `‖Y‖² = ∑_j ‖Y e_j‖²`. -/
lemma hs_eq_sum_mulVec {k : Type*} [Fintype k] (Y : Matrix k m ℂ) :
    hs Y = ∑ j, nsq (Y *ᵥ e hX j) := by
  rw [hs_eq_trace_re]
  have : Yᴴ * Y = Yᴴ * Y * (∑ j, vecMulVec (e hX j) (star (e hX j))) := by
    rw [sum_proj, Matrix.mul_one]
  rw [this, trace_mul_gram, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := nsq_mulVec' Y (e hX j)
  rw [← h, Complex.ofReal_re]

lemma ip_fc_left (g : ℝ → ℝ) (k : m) (w : m → ℂ) :
    ip (e hX k) (fc hX g *ᵥ w) = (g (ev hX k) : ℂ) * ip (e hX k) w := by
  have h1 : ip (e hX k) (fc hX g *ᵥ w) = ip ((fc hX g)ᴴ *ᵥ e hX k) w := by
    simp only [ip, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  rw [h1, (fc_herm hX g).eq, fc_mulVec_e, ip, star_smul, smul_dotProduct, ← ip]
  simp [Complex.conj_ofReal]

/-- **Commutators in an eigenbasis**:
`‖M g(X) − g(X) M‖² = ∑_{j,k} |⟨e_k, M e_j⟩|² (g(x_j) − g(x_k))²`. -/
lemma hs_comm_fc (M : Matrix m m ℂ) (g : ℝ → ℝ) :
    hs (M * fc hX g - fc hX g * M) =
      ∑ j, ∑ k, Complex.normSq (ip (e hX k) (M *ᵥ e hX j)) *
        (g (ev hX j) - g (ev hX k)) ^ 2 := by
  rw [hs_eq_sum_mulVec hX]
  refine sum_congr rfl fun j _ => ?_
  rw [nsq_eq_sum hX]
  refine sum_congr rfl fun k _ => ?_
  have h : ip (e hX k) ((M * fc hX g - fc hX g * M) *ᵥ e hX j) =
      ((g (ev hX j) - g (ev hX k) : ℝ) : ℂ) * ip (e hX k) (M *ᵥ e hX j) := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, fc_mulVec_e, mulVec_smul, ip,
      dotProduct_sub, ← ip, ← ip, ip_fc_left, ip, dotProduct_smul, ← ip, smul_eq_mul]
    push_cast; ring
  rw [h, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

end Spec

end Papers.LowTotalDegree.Joint
