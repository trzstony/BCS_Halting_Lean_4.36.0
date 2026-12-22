module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Lemma A.1: short Hermitian lists suffice

Source: revised `label-free-final.tex`, Appendix A.1, Lemma `lem:short`.

Write `q(X) = ⟨X, LX⟩ − A‖LX‖₂²` (real part, `⟨X,Y⟩ = tr(XᴴY)`). For every finite list `W` of
`D × D` matrices there is a Hermitian list `H₁, …, H_k` with `k(k+1)/2 ≤ D²` such that
`∑ H_j² = ½ ∑_a (W_aᴴW_a + W_aW_aᴴ)` and `∑ q(H_j) ≥ ∑ q(W_a)`.

## Main results

* `split_q`, `split_sq` — the Hermitian splitting `W = X + iY`.
* `exists_kernel` — the dimension count: if `k(k+1)/2 > D²` some nonzero real symmetric `B` has
  `∑ B_{ij} H_i H_j = 0`.
* `orth_diag`, `mix_expand` — orthogonal diagonalization and mixing.
* `reduce_step` — the rescaling `G_i ↦ √(1 + s b_i) G_i` that kills one entry.
* `shorten` — the iteration.
* `short_hermitian_list` — **Lemma A.1**.

## Hypotheses compared with the source

The source assumes `L` self-adjoint on matrix space and preserving Hermitian matrices. Only the
second property (with `ℂ`-linearity) is used, and `A` may be any real number; admissibility of
`W` is not needed for the two displayed relations (it transfers through the equality).
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n]

/-! ### The quadratic form -/

/-- The real bilinear form `Q(X, Y) = Re tr(Xᴴ L Y) − A Re tr((LX)ᴴ (LY))`. -/
noncomputable def qBil (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (A : ℝ) :
    Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => (Xᴴ * L Y).trace.re - A * ((L X)ᴴ * L Y).trace.re)
    (fun X X' Y => by
      simp only [conjTranspose_add, map_add, Matrix.add_mul, trace_add, Complex.add_re]; ring)
    (fun c X Y => by
      simp only [conjTranspose_smul, star_trivial, L.map_smul_of_tower, Matrix.smul_mul,
        trace_smul, Complex.smul_re, smul_eq_mul]; ring)
    (fun X Y Y' => by
      simp only [map_add, Matrix.mul_add, trace_add, Complex.add_re]; ring)
    (fun c X Y => by
      simp only [L.map_smul_of_tower, Matrix.mul_smul, trace_smul, Complex.smul_re,
        smul_eq_mul]; ring)

/-- `q(X) = Re⟨X, LX⟩ − A ‖LX‖₂²`. -/
noncomputable def qL (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (A : ℝ) (X : Matrix n n ℂ) : ℝ :=
  (Xᴴ * L X).trace.re - A * ((L X)ᴴ * L X).trace.re

lemma qL_eq (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (A : ℝ) (X : Matrix n n ℂ) :
    qL L A X = qBil L A X X := by
  simp only [qL, qBil, LinearMap.mk₂_apply]

/-! ### Hermitian splitting -/

/-- The trace of a product of two Hermitian matrices is real. -/
lemma im_trace_mul_herm {P R : Matrix n n ℂ} (hP : P.IsHermitian) (hR : R.IsHermitian) :
    (P * R).trace.im = 0 := by
  have h : star (P * R).trace = (P * R).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hP.eq, hR.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h

/-- `q(X + iY) = q(X) + q(Y)` for Hermitian `X, Y` when `L` preserves Hermitian matrices. -/
lemma split_q (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hL : ∀ X, X.IsHermitian → (L X).IsHermitian) (A : ℝ) {X Y : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    qL L A (X + Complex.I • Y) = qL L A X + qL L A Y := by
  have hLX := hL X hX
  have hLY := hL Y hY
  have h1 := im_trace_mul_herm hX hLY
  have h2 := im_trace_mul_herm hY hLX
  have h3 := im_trace_mul_herm hLX hLY
  have h4 := im_trace_mul_herm hLY hLX
  unfold qL
  simp only [map_add, map_smul, conjTranspose_add, conjTranspose_smul, hX.eq, hY.eq, hLX.eq,
    hLY.eq, Complex.star_def, Complex.conj_I, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_mul, one_mul,
    Complex.mul_im, Complex.add_im, h1, h2, h3, h4]
  ring

/-- The real part `X = ½(W + Wᴴ)`. -/
noncomputable def rePart (W : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℂ) • (W + Wᴴ)

/-- The imaginary part `Y = (−i/2)(W − Wᴴ)`. -/
noncomputable def imPart (W : Matrix n n ℂ) : Matrix n n ℂ := (-Complex.I / 2) • (W - Wᴴ)

omit [Fintype n] in
lemma rePart_herm (W : Matrix n n ℂ) : (rePart W).IsHermitian := by
  unfold IsHermitian rePart
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  congr 1
  simp

omit [Fintype n] in
lemma imPart_herm (W : Matrix n n ℂ) : (imPart W).IsHermitian := by
  unfold IsHermitian imPart
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have : star (-Complex.I / 2) = -(-Complex.I / 2) := by
    simp; ring
  rw [this, neg_smul, ← smul_neg, neg_sub]

omit [Fintype n] in
lemma re_add_im (W : Matrix n n ℂ) : rePart W + Complex.I • imPart W = W := by
  unfold rePart imPart
  rw [smul_smul]
  have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num
  rw [this, ← smul_add]
  rw [show W + Wᴴ + (W - Wᴴ) = (2 : ℂ) • W by rw [two_smul]; abel, smul_smul]
  norm_num

/-- `X² + Y² = ½ (WᴴW + WWᴴ)`. -/
lemma split_sq (W : Matrix n n ℂ) :
    rePart W * rePart W + imPart W * imPart W = (1 / 2 : ℂ) • (Wᴴ * W + W * Wᴴ) := by
  unfold rePart imPart
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub]
  have : (-Complex.I / 2) * (-Complex.I / 2) = -(1 / 4 : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  simp only [smul_add, smul_sub, smul_smul, this]
  module

/-! ### Mixing by a real matrix -/

/-- `G_i = ∑_j C_{ji} H_j`. -/
noncomputable def mixList {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) (H : ι → Matrix n n ℂ)
    (i : ι) : Matrix n n ℂ :=
  ∑ j, C j i • H j

omit [Fintype n] in
/-- Expansion of a weighted bilinear sum of a mixed list. -/
lemma mix_expand {M : Type*} [AddCommGroup M] [Module ℝ M] {ι : Type*} [Fintype ι]
    (P : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] M) (C : Matrix ι ι ℝ) (w : ι → ℝ)
    (H : ι → Matrix n n ℂ) :
    ∑ i, w i • P (mixList C H i) (mixList C H i) =
      ∑ j, ∑ l, (∑ i, C j i * w i * C l i) • P (H j) (H l) := by
  simp only [mixList, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1; ring

omit [Fintype n] in
lemma mixList_herm {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) {H : ι → Matrix n n ℂ}
    (hH : ∀ j, (H j).IsHermitian) (i : ι) : (mixList C H i).IsHermitian := by
  unfold mixList IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, star_trivial, (hH j).eq]

/-- Orthogonal diagonalization of a real symmetric matrix, entrywise. -/
lemma orth_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (hB : Bᵀ = B) :
    ∃ (C : Matrix ι ι ℝ) (β : ι → ℝ),
      (∀ j l, ∑ i, C j i * C l i = if j = l then 1 else 0) ∧
        ∀ j l, B j l = ∑ i, C j i * β i * C l i := by
  have hH : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hB]
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hUdef
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  refine ⟨U, hH.eigenvalues, fun j l => ?_, fun j l => ?_⟩
  · have := congrFun (congrFun hUU j) l
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  · have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    conv_lhs => rw [h]
    simp [Matrix.mul_apply, Matrix.star_apply, U, RCLike.ofReal_real_eq_id,
      Matrix.diagonal_apply, mul_assoc]

/-! ### The dimension count -/

/-- Real coordinates of a matrix: `(p, q) ↦ Re M_pq + Im M_pq`. -/
noncomputable def coordMap : Matrix n n ℂ →ₗ[ℝ] (n × n → ℝ) where
  toFun M := fun pq => (M pq.1 pq.2).re + (M pq.1 pq.2).im
  map_add' M M' := by
    funext pq
    simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, Pi.add_apply]
    ring
  map_smul' c M := by
    funext pq
    simp only [Matrix.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      RingHom.id_apply, Pi.smul_apply]
    ring

omit [Fintype n] in
lemma eq_zero_of_coordMap {N : Matrix n n ℂ} (hN : N.IsHermitian) (h : coordMap N = 0) :
    N = 0 := by
  ext p q
  have h1 := congrFun h (p, q)
  have h2 := congrFun h (q, p)
  have hpq : N q p = star (N p q) := (hN.apply q p).symm
  simp only [coordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1 h2
  rw [hpq, Complex.star_def, Complex.conj_re, Complex.conj_im] at h2
  apply Complex.ext <;> simp <;> linarith

/-- The symmetric matrix attached to `b : Sym2 ι → ℝ`. -/
def symOf {ι : Type*} (b : Sym2 ι → ℝ) : Matrix ι ι ℝ := fun i j => b s(i, j)

/-- `b ↦ ∑_{ij} b(ij) H_i H_j`. -/
noncomputable def quadMap {ι : Type*} [Fintype ι] (H : ι → Matrix n n ℂ) :
    (Sym2 ι → ℝ) →ₗ[ℝ] Matrix n n ℂ :=
  ∑ i, ∑ j, (LinearMap.proj s(i, j) : (Sym2 ι → ℝ) →ₗ[ℝ] ℝ).smulRight (H i * H j)

lemma quadMap_apply {ι : Type*} [Fintype ι] (H : ι → Matrix n n ℂ) (b : Sym2 ι → ℝ) :
    quadMap H b = ∑ i, ∑ j, symOf b i j • (H i * H j) := by
  simp [quadMap, symOf, LinearMap.sum_apply]

lemma quadMap_herm {ι : Type*} [Fintype ι] {H : ι → Matrix n n ℂ}
    (hH : ∀ j, (H j).IsHermitian) (b : Sym2 ι → ℝ) : (quadMap H b).IsHermitian := by
  rw [quadMap_apply, IsHermitian, conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, conjTranspose_mul,
    (hH _).eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [symOf, Sym2.eq_swap]

/-- **The dimension count.** If `k(k+1)/2 > D²`, a nonzero real symmetric `B` has
`∑ B_{ij} H_i H_j = 0`. -/
lemma exists_kernel {ι : Type*} [Fintype ι] {H : ι → Matrix n n ℂ}
    (hH : ∀ j, (H j).IsHermitian)
    (hcard : Fintype.card n ^ 2 < Nat.choose (Fintype.card ι + 1) 2) :
    ∃ B : Matrix ι ι ℝ, B ≠ 0 ∧ Bᵀ = B ∧ ∑ i, ∑ j, B i j • (H i * H j) = 0 := by
  classical
  have hlt : Module.finrank ℝ (n × n → ℝ) < Module.finrank ℝ (Sym2 ι → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Sym2.card,
      Fintype.card_prod, ← sq]
    exact hcard
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := coordMap.comp (quadMap H)) hlt
  obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hb
  have hN := eq_zero_of_coordMap (quadMap_herm hH b) hb
  refine ⟨symOf b, ?_, ?_, ?_⟩
  · intro h0
    apply hb0
    funext z
    induction z using Sym2.ind with
    | h i j => exact congrFun (congrFun h0 i) j
  · ext i j; simp only [transpose_apply, symOf, Sym2.eq_swap]
  · rw [← quadMap_apply]; exact hN

/-! ### The rescaling step -/

lemma trace_sq_pos {G : Matrix n n ℂ} (hG : G.IsHermitian) (h0 : G ≠ 0) :
    0 < (G * G).trace.re := by
  have hpsd : (Gᴴ * G).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self G
  have hnn := Complex.nonneg_iff.mp hpsd.trace_nonneg
  rw [hG.eq] at hnn
  rcases hnn.1.lt_or_eq with h | h
  · exact h
  · exfalso; apply h0
    have ht : (Gᴴ * G).trace = 0 := by
      rw [hG.eq]; apply Complex.ext <;> simp [← h, ← hnn.2]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht

/-- **The rescaling step.** Given a nonzero real `β` with `∑ β_i G_i² = 0`, some rescaling
`G'_i = √(1 + sβ_i) G_i` (or `G` itself, if an entry already vanishes) keeps `∑ G_i²`, does not
decrease `∑ q(G_i)`, and has a zero entry. -/
lemma reduce_step (Q : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ) {ι : Type*} [Fintype ι]
    {G : ι → Matrix n n ℂ} (hG : ∀ i, (G i).IsHermitian) {β : ι → ℝ}
    (hβ : β ≠ 0) (hzero : ∑ i, β i • (G i * G i) = 0) :
    ∃ i₀ : ι, ∃ G' : ι → Matrix n n ℂ, (∀ j, (G' j).IsHermitian) ∧ G' i₀ = 0 ∧
      ∑ j, G' j * G' j = ∑ j, G j * G j ∧ ∑ j, Q (G j) (G j) ≤ ∑ j, Q (G' j) (G' j) := by
  classical
  by_cases hz : ∃ i, G i = 0
  · obtain ⟨i, hi⟩ := hz
    exact ⟨i, G, hG, hi, rfl, le_rfl⟩
  push Not at hz
  set t : ι → ℝ := fun i => (G i * G i).trace.re
  have ht : ∀ i, 0 < t i := fun i => trace_sq_pos (hG i) (hz i)
  -- choose the sign of `β`
  set σ : ℝ := if 0 ≤ ∑ i, β i * Q (G i) (G i) then 1 else -1
  set β' : ι → ℝ := fun i => σ * β i
  have hσ : σ ≠ 0 := by simp only [σ]; split_ifs <;> norm_num
  have hβ'ne : β' ≠ 0 := by
    intro h; apply hβ; funext i
    have := congrFun h i
    simp only [β', Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left hσ
  have hzero' : ∑ i, β' i • (G i * G i) = 0 := by
    simp only [β', ← smul_smul, ← Finset.smul_sum, hzero, smul_zero]
  have hqpos : 0 ≤ ∑ i, β' i * Q (G i) (G i) := by
    simp only [β', mul_assoc, ← Finset.mul_sum, σ]
    split_ifs with h
    · linarith
    · push Not at h; linarith
  have htr : ∑ i, β' i * t i = 0 := by
    have := congrArg (fun M => (Matrix.trace M).re) hzero'
    simpa [trace_sum, Complex.re_sum, trace_smul, t] using this
  -- `β'` has a negative entry
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hβ (funext fun i => isEmptyElim i)
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ β' Finset.univ_nonempty
  have hneg : β' i₀ < 0 := by
    by_contra hge; push Not at hge
    have hall : ∀ i, 0 ≤ β' i := fun i => le_trans hge (hmin i (Finset.mem_univ i))
    apply hβ'ne; funext i
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hall j) (ht j).le).mp htr i (Finset.mem_univ i)
    simpa [(ht i).ne'] using hsum0
  set s : ℝ := -1 / β' i₀
  have hs : 0 < s := div_pos_of_neg_of_neg (by norm_num) hneg
  set f : ι → ℝ := fun i => 1 + s * β' i
  have h2 : s * β' i₀ = -1 := div_mul_cancel₀ (-1) hneg.ne
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    have h1 : s * β' i₀ ≤ s * β' i :=
      mul_le_mul_of_nonneg_left (hmin i (Finset.mem_univ i)) hs.le
    simp only [f]; linarith
  have hf0 : f i₀ = 0 := by simp only [f]; linarith
  refine ⟨i₀, fun i => Real.sqrt (f i) • G i, fun i => ?_, ?_, ?_, ?_⟩
  · unfold IsHermitian; rw [conjTranspose_smul, star_trivial, (hG i).eq]
  · simp only [hf0, Real.sqrt_zero, zero_smul]
  · have hsq : ∀ i, (Real.sqrt (f i) • G i) * (Real.sqrt (f i) • G i) =
        f i • (G i * G i) := fun i => by
      rw [smul_mul_smul_comm, Real.mul_self_sqrt (hf i)]
    simp only [hsq, f, add_smul, one_smul, Finset.sum_add_distrib, ← smul_smul,
      ← Finset.smul_sum, hzero', smul_zero, add_zero]
  · have hq : ∀ i, Q (Real.sqrt (f i) • G i) (Real.sqrt (f i) • G i) =
        f i * Q (G i) (G i) := fun i => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, Real.mul_self_sqrt (hf i)]
    simp only [hq, f, add_mul, one_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have := mul_nonneg hs.le hqpos
    linarith

/-! ### Iteration -/

/-- Dropping a zero entry. -/
lemma drop_zero {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → M) (i₀ : ι) (h : f i₀ = 0) : ∑ j : {j // j ≠ i₀}, f j = ∑ j, f j := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f i₀, h, zero_add]

/-- **The shortening iteration.** -/
theorem shorten (Q : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] ℝ) :
    ∀ k : ℕ, ∀ (ι : Type) [Fintype ι], Fintype.card ι = k →
      ∀ H : ι → Matrix n n ℂ, (∀ j, (H j).IsHermitian) →
      ∃ (m : ℕ) (G : Fin m → Matrix n n ℂ), (∀ j, (G j).IsHermitian) ∧
        Nat.choose (m + 1) 2 ≤ Fintype.card n ^ 2 ∧
        ∑ j, G j * G j = ∑ j, H j * H j ∧ ∑ j, Q (H j) (H j) ≤ ∑ j, Q (G j) (G j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ι _ hk H hH
  classical
  by_cases hsmall : Nat.choose (k + 1) 2 ≤ Fintype.card n ^ 2
  · let e : ι ≃ Fin k := (Fintype.equivFin ι).trans (finCongr hk)
    refine ⟨k, fun j => H (e.symm j), fun j => hH _, hsmall, ?_, ?_⟩
    · exact Equiv.sum_comp e.symm (fun i => H i * H i)
    · exact (Equiv.sum_comp e.symm (fun i => Q (H i) (H i))).symm.le
  push Not at hsmall
  obtain ⟨B, hB0, hBT, hBker⟩ := exists_kernel hH (hk ▸ hsmall)
  obtain ⟨C, β, hCC, hBC⟩ := orth_diag B hBT
  set G := mixList C H
  have hGh : ∀ i, (G i).IsHermitian := mixList_herm C hH
  have hβ : β ≠ 0 := by
    intro h0; apply hB0; ext j l
    rw [hBC]; simp [h0]
  have hzero : ∑ i, β i • (G i * G i) = 0 := by
    have := mix_expand (LinearMap.mul ℝ (Matrix n n ℂ)) C β H
    simp only [LinearMap.mul_apply'] at this
    rw [this, ← hBker]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hBC]
  have hsq : ∑ i, G i * G i = ∑ j, H j * H j := by
    have := mix_expand (LinearMap.mul ℝ (Matrix n n ℂ)) C (fun _ => 1) H
    simp only [LinearMap.mul_apply', one_smul, mul_one, hCC, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact this
  have hqmix : ∑ i, Q (G i) (G i) = ∑ j, Q (H j) (H j) := by
    have := mix_expand Q C (fun _ => 1) H
    simp only [one_smul, mul_one, hCC, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    exact this
  obtain ⟨i₀, G', hG'h, hG'0, hG'sq, hG'q⟩ := reduce_step Q hGh hβ hzero
  have hcard : Fintype.card {j // j ≠ i₀} < k := by
    rw [← hk]
    exact Fintype.card_subtype_lt (p := fun j => j ≠ i₀) (x := i₀) (by simp)
  obtain ⟨m, F, hFh, hFm, hFsq, hFq⟩ := ih _ hcard {j // j ≠ i₀} rfl (fun j => G' j)
    (fun j => hG'h j)
  refine ⟨m, F, hFh, hFm, ?_, ?_⟩
  · rw [hFsq, drop_zero (fun j => G' j * G' j) i₀ (by simp [hG'0]), hG'sq, hsq]
  · calc ∑ j, Q (H j) (H j) = ∑ i, Q (G i) (G i) := hqmix.symm
      _ ≤ ∑ j, Q (G' j) (G' j) := hG'q
      _ = ∑ j : {j // j ≠ i₀}, Q (G' j) (G' j) :=
          (drop_zero (fun j => Q (G' j) (G' j)) i₀ (by simp [hG'0])).symm
      _ ≤ _ := hFq

/-- **Lemma A.1 (short Hermitian lists suffice).** For every finite list `W` there is a Hermitian
list `H₁, …, H_k` with `k(k+1)/2 ≤ D²`, `∑ H_j² = ½ ∑_a (W_aᴴ W_a + W_a W_aᴴ)` and
`∑ q(H_j) ≥ ∑ q(W_a)`. -/
theorem short_hermitian_list (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hL : ∀ X, X.IsHermitian → (L X).IsHermitian) (A : ℝ) {m : ℕ}
    (W : Fin m → Matrix n n ℂ) :
    ∃ (k : ℕ) (H : Fin k → Matrix n n ℂ), (∀ j, (H j).IsHermitian) ∧
      Nat.choose (k + 1) 2 ≤ Fintype.card n ^ 2 ∧
      ∑ j, H j * H j = (1 / 2 : ℂ) • ∑ a, ((W a)ᴴ * W a + W a * (W a)ᴴ) ∧
      ∑ a, qL L A (W a) ≤ ∑ j, qL L A (H j) := by
  -- the split list on `Fin m ⊕ Fin m`
  set H₀ : Fin m ⊕ Fin m → Matrix n n ℂ := Sum.elim (fun a => rePart (W a))
    (fun a => imPart (W a))
  have hH₀ : ∀ j, (H₀ j).IsHermitian := by
    rintro (a | a)
    · exact rePart_herm _
    · exact imPart_herm _
  obtain ⟨k, H, hHh, hk, hsq, hq⟩ :=
    shorten (qBil L A) _ (Fin m ⊕ Fin m) rfl H₀ hH₀
  refine ⟨k, H, hHh, hk, ?_, ?_⟩
  · rw [hsq, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact split_sq (W a)
  · simp only [qL_eq] at hq ⊢
    refine le_trans (le_of_eq ?_) hq
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := split_q L hL A (rePart_herm (W a)) (imPart_herm (W a))
    rw [re_add_im] at this
    simpa [qL_eq, H₀] using this

end Papers.LowTotalDegree
