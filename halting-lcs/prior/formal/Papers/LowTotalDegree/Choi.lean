module

public import Papers.LowTotalDegree.Dilation
public import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Tactic

/-!
# Theorem 2.1 of `label-free-final`: Choi matrices, admissibility, `N` and minimax

Source: revised `label-free-final.tex`, Section 2 (Theorem `th:stability`, its preliminaries, the
minimax step of Section 2.1, and the final estimates of Section 2.3).

## Choi matrices and the overlap `N`

A CP map is given by a Kraus list `K : ι → M_n`. Its Choi matrix is `C = ∑_r |K_r⟩⟨K_r|` on
`M_n ≅ ℂ^{n×n}`. `N(X) = max_{‖u‖=‖v‖=1} ⟨u ⊗ v̄, C (u ⊗ v̄)⟩ = max ∑_r |⟨u, K_r v⟩|²`.

* `ovC_choi` — the product overlap of the Choi matrix is `∑_r |⟨u, K_r v⟩|²`.
* `ovC_add`, `ovC_smul`, `ovC_mono` — `N` is additive on Choi matrices (hence subadditive),
  homogeneous, and monotone in CP order.
* `mass_le` — summing the tests over pairs of basis vectors gives `m(X) ≤ n N(X)`, where
  `m(X) = t(X(I))`.
* `N_admissible_le_one`, `N_comp_left`, `N_comp_right` — for admissible `B`
  (`B(I), B^*(I) ⪯ I`), `N(B) ≤ 1` and `N(BX), N(XB) ≤ N(X)`.
* `ovC_omega` — `Ω(A) = t(A) I` has Choi matrix `I/n` and `N(Ω) = 1/n ≤ 1`.

## Minimax

`minimax_half` — for a compact convex domain and a score `u` with `u(x,y) + u(y,x) = 1`, concave
and upper semicontinuous in its first argument and convex and lower semicontinuous in its second,
there is `x` with `u(z,x) ≤ 1/2` for every `z`. This comes from PaperLib's Sion minimax theorem.
The source instead separates finitely many strict wins.

## The closing estimates

`feasible_bound` (`N(Q) ≤ λ·2B + 2 = B`), `start_feasible` (`R = Φ + Ω` is feasible), and
`final_estimate` (`u(z,x) > 7/12 − (1 − m(Y)) ≥ 1/2`, and `> 53/96` if `m(Y) ≥ 31/32`).
-/

@[expose] public section

namespace Papers.LowTotalDegree.Choi

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inner product `⟨u, w⟩ = ∑ ū_i w_i`. -/
def ip (u w : n → ℂ) : ℂ := star u ⬝ᵥ w

/-- `‖u‖² = ∑ |u_i|²`. -/
noncomputable def nsq (u : n → ℂ) : ℝ := ∑ i, Complex.normSq (u i)

/-- The vectorization `|K⟩` of a matrix. -/
def vecM (K : Matrix n n ℂ) : n × n → ℂ := fun x => K x.1 x.2

/-- The Choi matrix `∑_r |K_r⟩⟨K_r|` of a Kraus list. -/
def choi {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  ∑ r, vecMulVec (vecM (K r)) (star (vecM (K r)))

/-- The product vector `u ⊗ v̄`. -/
def prodVec (u v : n → ℂ) : n × n → ℂ := fun x => u x.1 * star (v x.2)

/-- The product overlap `⟨u ⊗ v̄, C (u ⊗ v̄)⟩`. -/
def ovC (C : Matrix (n × n) (n × n) ℂ) (u v : n → ℂ) : ℂ :=
  star (prodVec u v) ⬝ᵥ (C *ᵥ prodVec u v)

/-- The Kraus overlap `∑_r |⟨u, K_r v⟩|²`. -/
noncomputable def ovK {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) (u v : n → ℂ) : ℝ :=
  ∑ r, Complex.normSq (ip u (K r *ᵥ v))

omit [DecidableEq n] in
lemma ip_vecM (K : Matrix n n ℂ) (u v : n → ℂ) :
    star (prodVec u v) ⬝ᵥ vecM K = ip u (K *ᵥ v) := by
  simp only [dotProduct, ip, mulVec, Fintype.sum_prod_type, prodVec, vecM, Pi.star_apply,
    star_mul', star_star, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq n] in
/-- **The product overlap of a Choi matrix.** -/
theorem ovC_choi {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) (u v : n → ℂ) :
    ovC (choi K) u v = (ovK K u v : ℂ) := by
  have key : ∀ a φ : n × n → ℂ, star φ ⬝ᵥ (vecMulVec a (star a) *ᵥ φ) =
      (star φ ⬝ᵥ a) * (star a ⬝ᵥ φ) := by
    intro a φ
    simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [ovC, choi, sum_mulVec, dotProduct_sum, ovK, Complex.ofReal_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [key, ip_vecM]
  have : star (vecM (K r)) ⬝ᵥ prodVec u v = star (ip u (K r *ᵥ v)) := by
    rw [← ip_vecM, ← star_dotProduct_star, star_star]
  rw [this, RCLike.star_def, Complex.mul_conj]

omit [DecidableEq n] in
lemma ovC_add (C D : Matrix (n × n) (n × n) ℂ) (u v : n → ℂ) :
    ovC (C + D) u v = ovC C u v + ovC D u v := by
  simp only [ovC, add_mulVec, dotProduct_add]

omit [DecidableEq n] in
lemma ovC_smul (c : ℂ) (C : Matrix (n × n) (n × n) ℂ) (u v : n → ℂ) :
    ovC (c • C) u v = c * ovC C u v := by
  simp only [ovC, smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [DecidableEq n] in
/-- `N` is monotone in CP order. -/
lemma ovC_mono {C D : Matrix (n × n) (n × n) ℂ} (h : (D - C).PosSemidef) (u v : n → ℂ) :
    (ovC C u v).re ≤ (ovC D u v).re := by
  have := h.re_dotProduct_nonneg (prodVec u v)
  simp only [ovC, sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at this ⊢
  linarith

/-! ### Admissible maps -/

omit [DecidableEq n] in
lemma nsq_eq (u : n → ℂ) : (nsq u : ℂ) = ip u u := by
  simp only [nsq, ip, dotProduct, Pi.star_apply, Complex.ofReal_sum, RCLike.star_def,
    Complex.normSq_eq_conj_mul_self]

omit [DecidableEq n] in
lemma ip_eq_inner (u w : n → ℂ) :
    ip u w = inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ n) (WithLp.toLp 2 w) := by
  simp only [ip, dotProduct, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply,
    RCLike.star_def]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq n] in
lemma nsq_eq_norm (u : n → ℂ) : nsq u = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ n)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [nsq, Complex.normSq_eq_norm_sq]

omit [DecidableEq n] in
lemma normSq_ip_le (u w : n → ℂ) : Complex.normSq (ip u w) ≤ nsq u * nsq w := by
  rw [Complex.normSq_eq_norm_sq, ip_eq_inner, nsq_eq_norm, nsq_eq_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

omit [DecidableEq n] in
/-- `‖M v‖² = ⟨v, M^* M v⟩`. -/
lemma nsq_mulVec (M : Matrix n n ℂ) (v : n → ℂ) :
    (nsq (M *ᵥ v) : ℂ) = ip v ((Mᴴ * M) *ᵥ v) := by
  rw [nsq_eq]
  calc ip (M *ᵥ v) (M *ᵥ v) = (star v ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ v) := by rw [ip, star_mulVec]
    _ = star v ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
    _ = ip v ((Mᴴ * M) *ᵥ v) := by rw [mulVec_mulVec]; rfl

omit [DecidableEq n] in
lemma sum_ip {ι : Type*} [Fintype ι] (X : ι → Matrix n n ℂ) (v : n → ℂ) :
    ∑ r, ip v (X r *ᵥ v) = ip v ((∑ r, X r) *ᵥ v) := by
  simp only [ip, sum_mulVec, dotProduct_sum]

omit [DecidableEq n] in
/-- `∑_r ‖W_r^* u‖² = ⟨u, B(I) u⟩`. -/
lemma sum_nsq_conj {ι : Type*} [Fintype ι] (W : ι → Matrix n n ℂ) (u : n → ℂ) :
    (∑ r, (nsq ((W r)ᴴ *ᵥ u) : ℂ)) = ip u ((∑ r, W r * (W r)ᴴ) *ᵥ u) := by
  rw [← sum_ip]
  exact sum_congr rfl fun r _ => by rw [nsq_mulVec, conjTranspose_conjTranspose]

omit [DecidableEq n] in
/-- `∑_r ‖W_r v‖² = ⟨v, B^*(I) v⟩`. -/
lemma sum_nsq {ι : Type*} [Fintype ι] (W : ι → Matrix n n ℂ) (v : n → ℂ) :
    (∑ r, (nsq (W r *ᵥ v) : ℂ)) = ip v ((∑ r, (W r)ᴴ * W r) *ᵥ v) := by
  rw [← sum_ip]
  exact sum_congr rfl fun r _ => nsq_mulVec _ _

lemma ip_le_of_le_one {M : Matrix n n ℂ} (hM : M ≤ 1) (u : n → ℂ) :
    (ip u (M *ᵥ u)).re ≤ nsq u := by
  have := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hM)).re_dotProduct_nonneg u
  rw [sub_mulVec, one_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at this
  have h2 := congrArg Complex.re (nsq_eq u)
  rw [Complex.ofReal_re] at h2
  simp only [ip] at h2 ⊢
  linarith

/-- An admissible Kraus list: `B(I) ⪯ I` and `B^*(I) ⪯ I`. -/
def Admissible {ι : Type*} [Fintype ι] (W : ι → Matrix n n ℂ) : Prop :=
  ∑ r, W r * (W r)ᴴ ≤ 1 ∧ ∑ r, (W r)ᴴ * W r ≤ 1

/-- A uniform bound `∑_r |⟨u, K_r v⟩|² ≤ c ‖u‖² ‖v‖²`, i.e. `N(X) ≤ c`. -/
def NLe {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) (c : ℝ) : Prop :=
  ∀ u v : n → ℂ, ovK K u v ≤ c * nsq u * nsq v

omit [DecidableEq n] in
lemma ovK_conj (K W : Matrix n n ℂ) (u v : n → ℂ) :
    ip u ((W * K) *ᵥ v) = ip (Wᴴ *ᵥ u) (K *ᵥ v) := by
  rw [ip, ip, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

/-- **`N(B) ≤ 1` for admissible `B`.** -/
theorem N_admissible_le_one {ι : Type*} [Fintype ι] {W : ι → Matrix n n ℂ}
    (hW : Admissible W) : NLe W 1 := by
  intro u v
  have h1 : ∀ r, Complex.normSq (ip u (W r *ᵥ v)) ≤ nsq ((W r)ᴴ *ᵥ u) * nsq v := fun r => by
    have : ip u (W r *ᵥ v) = ip ((W r)ᴴ *ᵥ u) v := by
      rw [ip, ip, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
    rw [this]; exact normSq_ip_le _ _
  have h2 : ∑ r, nsq ((W r)ᴴ *ᵥ u) ≤ nsq u := by
    have := congrArg Complex.re (sum_nsq_conj W u)
    rw [Complex.re_sum] at this
    simp only [Complex.ofReal_re] at this
    rw [this]; exact ip_le_of_le_one hW.1 u
  have hv : 0 ≤ nsq v := sum_nonneg fun i _ => Complex.normSq_nonneg _
  calc ovK W u v ≤ ∑ r, nsq ((W r)ᴴ *ᵥ u) * nsq v := sum_le_sum fun r _ => h1 r
    _ = (∑ r, nsq ((W r)ᴴ *ᵥ u)) * nsq v := by rw [Finset.sum_mul]
    _ ≤ nsq u * nsq v := mul_le_mul_of_nonneg_right h2 hv
    _ = 1 * nsq u * nsq v := by ring

/-- **`N(BX) ≤ N(X)` for admissible `B`.** The Kraus list of `BX` is `(W_i K_r)`. -/
theorem N_comp_left {ι κ : Type*} [Fintype ι] [Fintype κ] {W : ι → Matrix n n ℂ}
    (hW : Admissible W) {K : κ → Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (hK : NLe K c) :
    NLe (fun x : ι × κ => W x.1 * K x.2) c := by
  intro u v
  have h2 : ∑ i, nsq ((W i)ᴴ *ᵥ u) ≤ nsq u := by
    have := congrArg Complex.re (sum_nsq_conj W u)
    rw [Complex.re_sum] at this
    simp only [Complex.ofReal_re] at this
    rw [this]; exact ip_le_of_le_one hW.1 u
  have hv : 0 ≤ nsq v := sum_nonneg fun i _ => Complex.normSq_nonneg _
  simp only [ovK, Fintype.sum_prod_type, ovK_conj]
  calc ∑ i, ∑ r, Complex.normSq (ip ((W i)ᴴ *ᵥ u) (K r *ᵥ v))
      ≤ ∑ i, c * nsq ((W i)ᴴ *ᵥ u) * nsq v := sum_le_sum fun i _ => hK _ v
    _ = c * (∑ i, nsq ((W i)ᴴ *ᵥ u)) * nsq v := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ c * nsq u * nsq v := by gcongr

/-- **`N(XB) ≤ N(X)` for admissible `B`.** The Kraus list of `XB` is `(K_r W_i)`. -/
theorem N_comp_right {ι κ : Type*} [Fintype ι] [Fintype κ] {W : ι → Matrix n n ℂ}
    (hW : Admissible W) {K : κ → Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (hK : NLe K c) :
    NLe (fun x : κ × ι => K x.1 * W x.2) c := by
  intro u v
  have h2 : ∑ i, nsq (W i *ᵥ v) ≤ nsq v := by
    have := congrArg Complex.re (sum_nsq W v)
    rw [Complex.re_sum] at this
    simp only [Complex.ofReal_re] at this
    rw [this]; exact ip_le_of_le_one hW.2 v
  have hu : 0 ≤ nsq u := sum_nonneg fun i _ => Complex.normSq_nonneg _
  simp only [ovK, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [← mulVec_mulVec]
  calc ∑ i, ∑ r, Complex.normSq (ip u (K r *ᵥ (W i *ᵥ v)))
      ≤ ∑ i, c * nsq u * nsq (W i *ᵥ v) := sum_le_sum fun i _ => hK u _
    _ = c * nsq u * ∑ i, nsq (W i *ᵥ v) := by rw [Finset.mul_sum]
    _ ≤ c * nsq u * nsq v := by gcongr

omit [DecidableEq n] in
/-- **`m(X) ≤ n N(X)`.** With `m(X) = t(X(I)) = (1/n) ∑_r ‖K_r‖²_F`, summing the tests over pairs
of basis vectors. -/
theorem mass_le {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) {c : ℝ} (hK : NLe K c) :
    (∑ r, ∑ i, ∑ j, Complex.normSq (K r i j)) / Fintype.card n ≤ Fintype.card n * c := by
  classical
  have hbasis : ∀ i j, ∑ r, Complex.normSq (K r i j) ≤ c := fun i j => by
    have := hK (Pi.single i 1) (Pi.single j 1)
    simp only [ovK, ip, mulVec_single, nsq] at this
    simpa [dotProduct, Pi.single_apply, Complex.normSq_apply] using this
  rcases (Fintype.card n).eq_zero_or_pos with h0 | hpos
  · rw [h0]; simp
  rw [div_le_iff₀ (by exact_mod_cast hpos)]
  calc ∑ r, ∑ i, ∑ j, Complex.normSq (K r i j) = ∑ i, ∑ j, ∑ r, Complex.normSq (K r i j) := by
        rw [Finset.sum_comm]; exact sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ _i : n, ∑ _j : n, c := sum_le_sum fun i _ => sum_le_sum fun j _ => hbasis i j
    _ = Fintype.card n * c * Fintype.card n := by simp; ring

/-! ### Minimax -/

/-- **Minimax for a symmetric score.** Let `X` be a nonempty compact convex set and
`u(x,y) + u(y,x) = 1` on `X`, with `u(·, x)` concave and upper semicontinuous and `u(z, ·)`
convex and lower semicontinuous. Then some `x ∈ X` has `u(z, x) ≤ 1/2` for all `z ∈ X`. -/
theorem minimax_half {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {X : Set E} (hne : X.Nonempty)
    (hconv : Convex ℝ X) (hcomp : IsCompact X) (u : E → E → ℝ)
    (hsym : ∀ x ∈ X, u x x = 1 / 2)
    (hlsc : ∀ z ∈ X, LowerSemicontinuousOn (u z) X) (hcvx : ∀ z ∈ X, ConvexOn ℝ X (u z))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun z => u z x) X)
    (hccv : ∀ x ∈ X, ConcaveOn ℝ X (fun z => u z x)) :
    ∃ x ∈ X, ∀ z ∈ X, u z x ≤ 1 / 2 := by
  obtain ⟨x, hx, heq⟩ := Optimization.exists_iSup_eq_iSup_iInf_of_quasiconvexOn_quasiconcaveOn
    (L := fun x z => u z x) (X := X) (Y := X) hne hconv hcomp hlsc
    (fun z hz => (hcvx z hz).quasiconvexOn) husc (fun x hx => (hccv x hx).quasiconcaveOn)
  refine ⟨x, hx, fun z hz => ?_⟩
  have h1 : ((u z x : ℝ) : EReal) ≤ ⨆ y ∈ X, ((u y x : ℝ) : EReal) := le_iSup₂_of_le z hz le_rfl
  have h2 : (⨆ y ∈ X, ⨅ x' ∈ X, ((u y x' : ℝ) : EReal)) ≤ ((1 / 2 : ℝ) : EReal) :=
    iSup₂_le fun y hy => iInf₂_le_of_le y hy (by rw [hsym y hy])
  have := h1.trans (heq ▸ h2)
  exact_mod_cast this

/-! ### The closing estimates of Section 2.3 -/

/-- **Feasibility of the competing pair.** With `B = 2/(1 − 2λ)`, `0 ≤ λ < 1/2`,
`N(Q) ≤ λ N(D_R) + 2 ≤ λ (N(RTΦ) + N(ΦTR)) + 2 ≤ 2λB + 2 = B`. -/
theorem feasible_bound {lam NQ NRTP NPTR : ℝ} (hl0 : 0 ≤ lam) (hl : lam < 1 / 2)
    (hQ : NQ ≤ lam * (NRTP + NPTR) + 2) (h1 : NRTP ≤ 2 / (1 - 2 * lam))
    (h2 : NPTR ≤ 2 / (1 - 2 * lam)) : NQ ≤ 2 / (1 - 2 * lam) := by
  have hpos : 0 < 1 - 2 * lam := by linarith
  have hB : 2 * lam * (2 / (1 - 2 * lam)) + 2 = 2 / (1 - 2 * lam) := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hl0]

/-- **The starting pair is feasible.** `N(Φ) + N(Ω) ≤ 2 ≤ B`. -/
theorem start_feasible {lam NPhi NOmega : ℝ} (hl0 : 0 ≤ lam) (hl : lam < 1 / 2)
    (hP : NPhi ≤ 1) (hO : NOmega ≤ 1) : NPhi + NOmega ≤ 2 / (1 - 2 * lam) := by
  have hpos : 0 < 1 - 2 * lam := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith

/-- **The final estimate.** `u ≥ r(F) ≥ p(F) − (1 − m(Y))` with `p(F) > 7/12` gives
`u > 1/2` when `m(Y) ≥ 11/12`, and `u > 53/96` when `m(Y) ≥ 31/32`. -/
theorem final_estimate {u rF pF mY : ℝ} (hu : rF ≤ u) (hr : pF - (1 - mY) ≤ rF)
    (hp : 7 / 12 < pF) : (11 / 12 ≤ mY → 1 / 2 < u) ∧ (31 / 32 ≤ mY → 53 / 96 < u) :=
  ⟨fun h => by linarith, fun h => by linarith⟩

/-- `Ω(A) = t(A) I` has Choi matrix `I/n`, so `N(Ω) = ‖u‖²‖v‖²/n`. -/
theorem ovC_omega (u v : n → ℂ) :
    ovC ((1 / (Fintype.card n : ℂ)) • (1 : Matrix (n × n) (n × n) ℂ)) u v =
      (nsq u * nsq v / Fintype.card n : ℝ) := by
  rw [ovC_smul, ovC, one_mulVec]
  have : star (prodVec u v) ⬝ᵥ prodVec u v = (nsq u * nsq v : ℝ) := by
    simp only [dotProduct, Fintype.sum_prod_type, prodVec, Pi.star_apply, star_mul',
      nsq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul_sum, RCLike.star_def,
      Complex.normSq_eq_conj_mul_self, Complex.conj_conj]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [this]; push_cast; ring

end Papers.LowTotalDegree.Choi
