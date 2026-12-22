module

public import Papers.LowTotalDegree.Merge
import Mathlib.Tactic

/-!
# Lemma 4.1: the dilation computations (`tensor-stability`, revised)

Source: revised `tensor-stability.tex`, Section 4, proof of Lemma `lem:spec`.

The real-number consequences of these computations (the constants `64e`, `4t√e`,
`(4(1+χ)+8)√e`, `A = 4`, `16√e`, and the optional linear slack) are in
`TensorBookkeeping.lean` (`spec_commutator`, `spec_list_bound`, `linear_slack`). This file proves
the operator steps that those lemmas take as hypotheses.

* `naimark` — a POVM `A_g` dilates to the projections `E_g = I ⊗ |g⟩⟨g|` by the isometry
  `ξ ↦ ∑_g √A_g ξ ⊗ |g⟩`.
* `sign_expansion` — for an isometry `V` and Hermitian involutions `R, H`,
  `‖RV − VH‖²_HS = 2D − 2 Re tr(V^* R V H)`. Normalized by `D`, this is `4` times the sign loss
  `(1 − Re τ(MH))/2` with `M = V^* R V`: this is `E‖R_iV − VH_i‖₂² = 4e`.
* `telescope` — `‖R₁R₂V − VH₁H₂‖ ≤ ‖R₂V − VH₂‖ + ‖R₁V − VH₁‖`, so products of length `t`
  cost `E‖RV − VH‖₂² ≤ 4t²e`.
* `commutator_bound` — if `R₁, R₂` commute, then averaged over any coupling of two queries whose
  marginals each have `E‖R_iV − VH_i‖² ≤ 4e`, the mean squared commutator of `H₁, H₂` is at most
  `64e`.
* `conj_diff`, `list_left`, `list_right` — the difference of conjugated matrices is
  `Z W (RV)^* + (VH) W Z^*` with `Z = RV − VH`, and for an admissible list both pieces have
  direct-sum norm at most `‖Z‖`. So pairing with a list of norm at most one costs at most
  `2‖Z‖`.

The source dilates all block measurements by one common isometry, padding to a common space.
These computations only ever compare operators built from a single block, so a dilation for each
block suffices; the common-isometry padding is not needed for them.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Dilation

open Matrix Finset Comparison
open scoped MatrixOrder ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ### The Hilbert–Schmidt norm of rectangular matrices -/

/-- A rectangular matrix as a Euclidean vector. -/
noncomputable def hs {p q : Type*} [Fintype p] [Fintype q] (Z : Matrix p q ℂ) :
    EuclideanSpace ℂ (p × q) :=
  WithLp.toLp 2 fun x => Z x.1 x.2

lemma hs_sub {p q : Type*} [Fintype p] [Fintype q] (Z W : Matrix p q ℂ) :
    hs (Z - W) = hs Z - hs W := rfl

lemma hs_add {p q : Type*} [Fintype p] [Fintype q] (Z W : Matrix p q ℂ) :
    hs (Z + W) = hs Z + hs W := rfl

lemma hs_norm_sq {p q : Type*} [Fintype p] [Fintype q] (Z : Matrix p q ℂ) :
    ‖hs Z‖ ^ 2 = (Zᴴ * Z).trace.re := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, Matrix.trace,
    Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [hs, PiLp.toLp_apply, conjTranspose_apply, RCLike.star_def]
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Left multiplication by a matrix with `U^* U = I` preserves the norm. -/
lemma hs_mul_left {p q r : Type*} [Fintype p] [Fintype q] [Fintype r] [DecidableEq p]
    {U : Matrix r p ℂ} (hU : Uᴴ * U = 1) (Z : Matrix p q ℂ) : ‖hs (U * Z)‖ = ‖hs Z‖ := by
  have : ‖hs (U * Z)‖ ^ 2 = ‖hs Z‖ ^ 2 := by
    rw [hs_norm_sq, hs_norm_sq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U Z,
      hU, Matrix.one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- Right multiplication by a matrix with `K K^* = I` preserves the norm. -/
lemma hs_mul_right {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    {K : Matrix q q ℂ} (hK : K * Kᴴ = 1) (Z : Matrix p q ℂ) : ‖hs (Z * K)‖ = ‖hs Z‖ := by
  have : ‖hs (Z * K)‖ ^ 2 = ‖hs Z‖ ^ 2 := by
    rw [hs_norm_sq, hs_norm_sq, conjTranspose_mul,
      show Kᴴ * Zᴴ * (Z * K) = Kᴴ * (Zᴴ * Z * K) by simp only [Matrix.mul_assoc], trace_mul_comm,
      Matrix.mul_assoc, hK, Matrix.mul_one]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-! ### Naimark dilation -/

/-- The Naimark isometry `ξ ↦ ∑_g √A_g ξ ⊗ |g⟩`. -/
noncomputable def naimarkV {G : Type*} (A : G → Matrix n n ℂ) : Matrix (n × G) n ℂ :=
  of fun x j => CFC.sqrt (A x.2) x.1 j

/-- The projection onto the `g`-th copy. -/
def naimarkE {G : Type*} [DecidableEq G] (g : G) : Matrix (n × G) (n × G) ℂ :=
  diagonal fun x => if x.2 = g then 1 else 0

/-- **Naimark dilation.** `V^* V = I`, the `E_g` are projections summing to `I`, and
`V^* E_g V = A_g`. -/
theorem naimark {G : Type*} [Fintype G] [DecidableEq G] {A : G → Matrix n n ℂ}
    (hA : IsPOVM A) :
    (naimarkV A)ᴴ * naimarkV A = 1 ∧ (∀ g : G, (naimarkE (n := n) g)ᴴ = naimarkE (n := n) g ∧
      naimarkE (n := n) g * naimarkE (n := n) g = naimarkE (n := n) g) ∧
      ∑ g : G, naimarkE (n := n) g = 1 ∧
      ∀ g : G, (naimarkV A)ᴴ * naimarkE (n := n) g * naimarkV A = A g := by
  -- entries of `V^* diag(d) V`
  have key : ∀ (d : n × G → ℂ) (i j : n), ((naimarkV A)ᴴ * diagonal d * naimarkV A) i j =
      ∑ g, ∑ k, star (CFC.sqrt (A g) k i) * d (k, g) * CFC.sqrt (A g) k j := by
    intro d i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [mul_diagonal, conjTranspose_apply, naimarkV, of_apply]
  have hsq : ∀ g i j, ∑ k, star (CFC.sqrt (A g) k i) * CFC.sqrt (A g) k j = A g i j := by
    intro g i j
    have h1 := congrFun (congrFun (Merge.sqrt_sq (hA.1 g)) i) j
    rw [Matrix.mul_apply] at h1
    rw [← h1]
    refine sum_congr rfl fun k _ => ?_
    have h2 := congrFun (congrFun (Merge.sqrt_herm (A g)) i) k
    rw [conjTranspose_apply] at h2
    rw [h2]
  have hE : ∀ g : G, naimarkE (n := n) g = diagonal fun x => if x.2 = g then 1 else 0 :=
    fun g => rfl
  refine ⟨?_, fun g => ⟨?_, ?_⟩, ?_, fun g => ?_⟩
  · ext i j
    have := key (fun _ => 1) i j
    rw [show diagonal (fun _ : n × G => (1 : ℂ)) = 1 from diagonal_one, Matrix.mul_one] at this
    rw [this]
    simp only [mul_one, hsq]
    rw [← Matrix.sum_apply, hA.2]
  · rw [hE, diagonal_conjTranspose]
    congr 1; ext x; by_cases h : x.2 = g <;> simp [h]
  · rw [hE, diagonal_mul_diagonal]
    congr 1; ext x; by_cases h : x.2 = g <;> simp [h]
  · ext x y
    rw [Matrix.sum_apply]
    simp only [hE, diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y <;> simp [hxy]
  · ext i j
    rw [hE, key]
    rw [Finset.sum_eq_single g]
    · simp only [ite_true, mul_one, hsq]
    · intro g' _ hg'
      exact sum_eq_zero fun k _ => by simp [hg']
    · simp

/-! ### Expansion, telescoping and the commutator -/

variable {V : Matrix m n ℂ}

/-- **Expansion.** `‖RV − VH‖² = 2D − 2 Re tr(V^* R V H)` for Hermitian involutions `R, H`. -/
theorem sign_expansion (hV : Vᴴ * V = 1) {R : Matrix m m ℂ} {H : Matrix n n ℂ}
    (hR : Rᴴ = R) (hR2 : R * R = 1) (hH : Hᴴ = H) (hH2 : H * H = 1) :
    ‖hs (R * V - V * H)‖ ^ 2 = 2 * Fintype.card n - 2 * (Vᴴ * R * V * H).trace.re := by
  rw [hs_norm_sq]
  have : (R * V - V * H)ᴴ * (R * V - V * H) =
      1 - Vᴴ * R * V * H - H * (Vᴴ * R * V) + 1 := by
    simp only [conjTranspose_sub, conjTranspose_mul, hR, hH, Matrix.sub_mul, Matrix.mul_sub]
    rw [show Vᴴ * R * (R * V) = Vᴴ * (R * R) * V by simp only [Matrix.mul_assoc], hR2,
      Matrix.mul_one, hV, show H * Vᴴ * (V * H) = H * (Vᴴ * V) * H by simp only [Matrix.mul_assoc],
      hV, Matrix.mul_one, hH2]
    simp only [Matrix.mul_assoc]
    abel
  rw [this, trace_add, trace_sub, trace_sub, trace_mul_comm H, trace_one]
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re]
  ring

/-- **Telescoping.** For `R₁^* R₁ = I` and `H₂ H₂^* = I`. -/
theorem telescope {R₁ R₂ : Matrix m m ℂ} {H₁ H₂ : Matrix n n ℂ} (hR₁ : R₁ᴴ * R₁ = 1)
    (hH₂ : H₂ * H₂ᴴ = 1) :
    ‖hs (R₁ * R₂ * V - V * (H₁ * H₂))‖ ≤ ‖hs (R₂ * V - V * H₂)‖ + ‖hs (R₁ * V - V * H₁)‖ := by
  have : R₁ * R₂ * V - V * (H₁ * H₂) = R₁ * (R₂ * V - V * H₂) + (R₁ * V - V * H₁) * H₂ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [this, hs_add, ← hs_mul_left hR₁ (R₂ * V - V * H₂), ← hs_mul_right hH₂ (R₁ * V - V * H₁)]
  exact norm_add_le _ _

lemma invol_unitary {H : Matrix n n ℂ} (hH : Hᴴ = H) (hH2 : H * H = 1) :
    Hᴴ * H = 1 ∧ H * Hᴴ = 1 := by rw [hH]; exact ⟨hH2, hH2⟩

/-- **The averaged commutator bound `64e`.** Over a coupling `π` of two queries, let `R₁, R₂` be
commuting Hermitian involutions on the dilation and `H₁, H₂` Hermitian involutions on the input,
with `E‖R_kV − VH_k‖² ≤ 4e` for each marginal. Then `E‖H₁H₂ − H₂H₁‖² ≤ 64e`. -/
theorem commutator_bound {J : Type*} [Fintype J] (π : J → ℝ) (hπ : ∀ j, 0 ≤ π j)
    (V : J → Matrix m n ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1)
    (R₁ R₂ : J → Matrix m m ℂ) (H₁ H₂ : J → Matrix n n ℂ)
    (hR₁ : ∀ j, (R₁ j)ᴴ = R₁ j ∧ R₁ j * R₁ j = 1) (hR₂ : ∀ j, (R₂ j)ᴴ = R₂ j ∧ R₂ j * R₂ j = 1)
    (hH₁ : ∀ j, (H₁ j)ᴴ = H₁ j ∧ H₁ j * H₁ j = 1) (hH₂ : ∀ j, (H₂ j)ᴴ = H₂ j ∧ H₂ j * H₂ j = 1)
    (hcomm : ∀ j, R₁ j * R₂ j = R₂ j * R₁ j) {e : ℝ}
    (h₁ : ∑ j, π j * ‖hs (R₁ j * V j - V j * H₁ j)‖ ^ 2 ≤ 4 * e)
    (h₂ : ∑ j, π j * ‖hs (R₂ j * V j - V j * H₂ j)‖ ^ 2 ≤ 4 * e) :
    ∑ j, π j * ‖hs (H₁ j * H₂ j - H₂ j * H₁ j)‖ ^ 2 ≤ 64 * e := by
  have hpt : ∀ j, ‖hs (H₁ j * H₂ j - H₂ j * H₁ j)‖ ^ 2 ≤
      8 * (‖hs (R₁ j * V j - V j * H₁ j)‖ ^ 2 + ‖hs (R₂ j * V j - V j * H₂ j)‖ ^ 2) := by
    intro j
    set a := ‖hs (R₁ j * V j - V j * H₁ j)‖
    set b := ‖hs (R₂ j * V j - V j * H₂ j)‖
    have t1 := telescope (V := V j) (invol_unitary (hR₁ j).1 (hR₁ j).2).1
      (invol_unitary (hH₂ j).1 (hH₂ j).2).2 (R₂ := R₂ j) (H₁ := H₁ j)
    have t2 := telescope (V := V j) (invol_unitary (hR₂ j).1 (hR₂ j).2).1
      (invol_unitary (hH₁ j).1 (hH₁ j).2).2 (R₂ := R₁ j) (H₁ := H₂ j)
    have hid : V j * (H₁ j * H₂ j - H₂ j * H₁ j) =
        -(R₁ j * R₂ j * V j - V j * (H₁ j * H₂ j)) + (R₂ j * R₁ j * V j - V j * (H₂ j * H₁ j)) := by
      rw [hcomm j, Matrix.mul_sub]; abel
    have hc : ‖hs (H₁ j * H₂ j - H₂ j * H₁ j)‖ ≤ 2 * (a + b) := by
      rw [← hs_mul_left (hV j), hid, hs_add]
      refine (norm_add_le _ _).trans ?_
      have hneg : hs (-(R₁ j * R₂ j * V j - V j * (H₁ j * H₂ j))) =
          -hs (R₁ j * R₂ j * V j - V j * (H₁ j * H₂ j)) := rfl
      rw [hneg, norm_neg]
      linarith
    have ha := norm_nonneg (hs (R₁ j * V j - V j * H₁ j))
    have hb := norm_nonneg (hs (R₂ j * V j - V j * H₂ j))
    have := pow_le_pow_left₀ (norm_nonneg _) hc 2
    nlinarith [sq_nonneg (a - b)]
  calc ∑ j, π j * ‖hs (H₁ j * H₂ j - H₂ j * H₁ j)‖ ^ 2
      ≤ ∑ j, π j * (8 * (‖hs (R₁ j * V j - V j * H₁ j)‖ ^ 2 +
          ‖hs (R₂ j * V j - V j * H₂ j)‖ ^ 2)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpt j) (hπ j)
    _ = 8 * (∑ j, π j * ‖hs (R₁ j * V j - V j * H₁ j)‖ ^ 2 +
          ∑ j, π j * ‖hs (R₂ j * V j - V j * H₂ j)‖ ^ 2) := by
        rw [← sum_add_distrib, Finset.mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ 64 * e := by linarith

/-! ### Conjugated lists -/

omit [DecidableEq m] [DecidableEq n] in
/-- **The difference of conjugated matrices.** With `Z = RV − VH`,
`(RV) W (RV)^* − (VH) W (VH)^* = Z W (RV)^* + (VH) W Z^*`. -/
theorem conj_diff (R : Matrix m m ℂ) (H W : Matrix n n ℂ) :
    (R * V) * W * (R * V)ᴴ - (V * H) * W * (V * H)ᴴ =
      (R * V - V * H) * W * (R * V)ᴴ + (V * H) * W * (R * V - V * H)ᴴ := by
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
  abel

omit [DecidableEq m] in
/-- `∑_a ‖Z W_a Y^*‖² ≤ ‖Z‖²` when `Y^* Y = I` and `∑_a W_a W_a^* ⪯ I`. -/
theorem list_left {S : Type*} [Fintype S] {Z Y : Matrix m n ℂ} (hY : Yᴴ * Y = 1)
    {W : S → Matrix n n ℂ} (hW : ∑ a, W a * (W a)ᴴ ≤ 1) :
    ∑ a, ‖hs (Z * W a * Yᴴ)‖ ^ 2 ≤ ‖hs Z‖ ^ 2 := by
  have hYc : (Yᴴ)ᴴ * Yᴴ = Y * Yᴴ := by rw [conjTranspose_conjTranspose]
  have h1 : ∀ a, ‖hs (Z * W a * Yᴴ)‖ ^ 2 = (Z * (W a * (W a)ᴴ) * Zᴴ).trace.re := fun a => by
    rw [hs_norm_sq, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
    rw [show Z * W a * Yᴴ * (Y * (Z * W a)ᴴ) = Z * W a * (Yᴴ * Y) * (Z * W a)ᴴ by
      simp only [Matrix.mul_assoc], hY, Matrix.mul_one, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [h1]
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hs_norm_sq,
    trace_mul_comm Zᴴ]
  have hpsd := ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hW)).mul_mul_conjTranspose_same
    Z).trace_nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub] at hpsd
  have := (Complex.nonneg_iff.mp hpsd).1
  rw [Complex.sub_re] at this
  linarith

omit [DecidableEq m] in
/-- `∑_a ‖Y W_a Z^*‖² ≤ ‖Z‖²` when `Y^* Y = I` and `∑_a W_a^* W_a ⪯ I`. -/
theorem list_right {S : Type*} [Fintype S] {Z Y : Matrix m n ℂ} (hY : Yᴴ * Y = 1)
    {W : S → Matrix n n ℂ} (hW : ∑ a, (W a)ᴴ * W a ≤ 1) :
    ∑ a, ‖hs (Y * W a * Zᴴ)‖ ^ 2 ≤ ‖hs Z‖ ^ 2 := by
  have h1 : ∀ a, ‖hs (Y * W a * Zᴴ)‖ ^ 2 = (Z * ((W a)ᴴ * W a) * Zᴴ).trace.re := fun a => by
    rw [Matrix.mul_assoc, hs_mul_left hY, hs_norm_sq, conjTranspose_mul,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp only [h1]
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hs_norm_sq,
    trace_mul_comm Zᴴ]
  have hpsd := ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hW)).mul_mul_conjTranspose_same
    Z).trace_nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub] at hpsd
  have := (Complex.nonneg_iff.mp hpsd).1
  rw [Complex.sub_re] at this
  linarith

end Papers.LowTotalDegree.Dilation
