module

public import Papers.LowTotalDegree.ChoiComp
public import Papers.LowTotalDegree.Resolvent
public import Papers.LowTotalDegree.Parallel
public import Papers.LowTotalDegree.Choi
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

/-!
# The competing pair beats the minimax pair (`label-free-final`, §2.3)

Source: revised `label-free-final.tex`, Section 2.3 ("Use the parallel sum", "Compare the two
positive functionals").

Fix a pair `x = (Φ, R)` with coordinates `(v_a, d_a)` (`coordOf`), and put `Ξ_a = |v_a⟩⟨v_a|`.
Given the data of Theorem 2.1 (`CompData`: `T`, `𝓛`, `V_0`), and `Z ⪰ Y = 𝓛(ΦTΦ)`,
`Q ⪰ 𝓛(D_R)` with `D_R = RTΦ + ΦTR`, we show
`u(z, x) ≥ r(F) ≥ p(F) − (1 − m(Y))`, `F = (D₂+D₃)/H`, where `p(F) > 7/12` by Lemma 2.2.

## Main results

* `score_ge_r` — **"Use the parallel sum"**: `u(z,x) ≥ r((D₂+D₃)/H)`,
  `r(a⊗b⊗c) = t(Ξ(a)(I) 𝓛(Ξ(b)TΞ(c))(I))`.
* `r_le_p` — **"Compare the two positive functionals"**: `r ≤ p` atom by atom, for
  `Ψ(a) = V_0 Ξ(a) V_0^*`.
* `competing_pair` — `u(z,x) > 1/2` when `m(Y) ≥ 11/12`, and `u(z,x) > 53/96` when
  `m(Y) ≥ 31/32`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.ChoiMap

open Matrix Finset Score
open scoped Kronecker ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "𝓜" n => Matrix (n × n) (n × n) ℂ

set_option linter.unusedSectionVars false

/-! ### Helpers -/

/-- `tr(X A) ≥ 0` for positive `X`, `A`. -/
lemma trace_mul_nonneg' {m : Type*} [Fintype m] {X A : Matrix m m ℂ}
    (hX : X.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (X * A).trace := by
  classical
  set hH := hA.isHermitian
  set B : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) *
    diagonal (fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ))
  have hAB : A = B * Bᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [B, conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    congr 3
    ext i
    simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    rfl
  have e : (X * (B * Bᴴ)).trace = (Bᴴ * X * B).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [hAB, e]
  exact (hX.conjTranspose_mul_mul_same B).trace_nonneg

lemma trace_mul_nonneg {m : Type*} [Fintype m] {X A : Matrix m m ℂ}
    (hX : X.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (X * A).trace.re :=
  (Complex.nonneg_iff.mp (trace_mul_nonneg' hX hA)).1

lemma dotProduct_eq_trace {m : Type*} [Fintype m] (M : Matrix m m ℂ) (x : m → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) = (vecMulVec x (star x) * M).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Over `ℂ`, nonnegative quadratic forms make a positive semidefinite matrix. -/
lemma posSemidef_of_forall {m : Type*} [Fintype m] {M : Matrix m m ℂ}
    (h : ∀ x, 0 ≤ star x ⬝ᵥ (M *ᵥ x)) : M.PosSemidef := by
  classical
  rw [← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff_complex]
  intro x
  have hx := h (WithLp.ofLp x)
  have e : inner ℂ (M.toEuclideanLin x) x =
      star (star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, ← star_dotProduct_star, star_star,
      dotProduct_comm]
    rfl
  rw [e]
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp hx
  refine ⟨?_, ?_⟩
  · apply Complex.ext <;> simp [← h2]
  · simpa using h1

/-- `qf (K X K^*) m = qf X (K^* m)` for rectangular `K`. -/
lemma qf_congr_rect {ι κ : Type*} [Fintype ι] [Fintype κ] (K : Matrix ι κ ℂ)
    (X : Matrix κ κ ℂ) (m : ι → ℂ) : qf (K * X * Kᴴ) m = qf X (Kᴴ *ᵥ m) := by
  unfold qf
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose,
    ← dotProduct_mulVec]

/-- **The parallel sum dominates the atomwise parallel sums** (`(eq:parallel)` in the
quadratic-form version). -/
lemma par_sum_ge {ι κ : Type*} [Fintype ι] [Fintype κ] (H : κ → Matrix ι ι ℂ)
    (hH : ∀ k, (H k).PosSemidef) (p q : κ → ℝ) (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (w : ι → ℂ) :
    ∑ k, parScalar (p k) (q k) * qf (H k) w ≤
      par (∑ k, (p k : ℂ) • H k) (∑ k, (q k : ℂ) • H k) w := by
  have hqf : ∀ (M : Matrix ι ι ℂ) v, qform M v = qf M v := fun M v => by
    rw [qform_expand]; unfold qf
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  refine le_ciInf fun x => ?_
  have := parallel_sum_ge H hH p q hp hq x (w - x)
  rw [add_sub_cancel, qform_sum_smul] at this
  simpa only [hqf] using this

omit [DecidableEq n] in
lemma kron_sum_left' {ι α β γ δ : Type*} (s : Finset ι) (A : ι → Matrix α β ℂ)
    (B : Matrix γ δ ℂ) : (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext x y; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [DecidableEq n] in
lemma kron_sum_right' {ι α β γ δ : Type*} (s : Finset ι) (A : Matrix α β ℂ)
    (B : ι → Matrix γ δ ℂ) : A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext x y; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma sum_triple {α β : Type*} [Fintype α] [AddCommMonoid β] (f : α × α × α → β) :
    ∑ k, f k = ∑ a, ∑ b, ∑ c, f (a, b, c) := by
  simp only [Fintype.sum_prod_type]

omit [DecidableEq n] in
lemma sub_kron {α β γ δ : Type*} (A B : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext x y; simp [kroneckerMap_apply, sub_mul]

/-! ### The data of Theorem 2.1 -/

/-- The data of Theorem 2.1 used in Section 2.3. `𝓛` acts on Choi matrices and is real linear and
positive; `V_0` is positive and bistochastic, with Hilbert–Schmidt adjoint `V_0^*`; and
hypothesis (i) holds with `G_0 = V_0^* V_0`. -/
structure CompData (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The Choi matrix of `T`. -/
  T : 𝓜 n
  T_psd : T.PosSemidef
  /-- `𝓛` on Choi matrices. -/
  L : (𝓜 n) →ₗ[ℝ] 𝓜 n
  L_pos : ∀ C : 𝓜 n, C.PosSemidef → (L C).PosSemidef
  V0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  V0adj : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  V0_pos : IsPositiveMap V0
  V0_adj : ∀ A B : Matrix n n ℂ, (Aᴴ * V0 B).trace = ((V0adj A)ᴴ * B).trace
  V0_one : V0 1 = 1
  V0adj_one : V0adj 1 = 1
  /-- (i): `T(X) ⪯ G_0(X)` for `X ⪰ 0`. -/
  hT : ∀ X : Matrix n n ℂ, X.PosSemidef → (V0adj (V0 X) - ofChoi T X).PosSemidef
  /-- (i): `(𝓛Γ)(I) ⪯ G_0(Γ(I))` for CP `Γ`. -/
  hL : ∀ Γ : 𝓜 n, Γ.PosSemidef → (V0adj (V0 (ofChoi Γ 1)) - ofChoi (L Γ) 1).PosSemidef

namespace CompData

variable (D : CompData n)

/-- `tr((V_0 A)^* B) = tr(A^* V_0^* B)`. -/
lemma V0_adj' (A B : Matrix n n ℂ) : ((D.V0 A)ᴴ * B).trace = (Aᴴ * D.V0adj B).trace := by
  have h := congrArg star (D.V0_adj B A)
  rw [← trace_conjTranspose, ← trace_conjTranspose] at h
  simpa [conjTranspose_mul] using h

/-- **Trace duality gives positivity of `V_0^*`.** -/
lemma V0adj_pos : IsPositiveMap D.V0adj := by
  intro A hA
  refine posSemidef_of_forall fun x => ?_
  have hx : (vecMulVec x (star x)).PosSemidef := posSemidef_vecMulVec_self_star x
  rw [dotProduct_eq_trace, ← hx.isHermitian.eq, ← D.V0_adj', (D.V0_pos _ hx).isHermitian.eq]
  exact trace_mul_nonneg' (D.V0_pos _ hx) hA

end CompData

/-! ### "Use the parallel sum" -/

section ParallelStep

variable (D : CompData n) {P R : 𝓜 n} (hx : PairHyp P R)

/-- `𝓛(Ξ_b T Ξ_c)` for rank-one atoms `Ξ_a = |v_a⟩⟨v_a|` of `x`. -/
noncomputable def Rbc (b c : n × n) : 𝓜 n :=
  D.L (comp (comp ((coordOf hx).atom b) D.T) ((coordOf hx).atom c))

lemma Rbc_psd (b c : n × n) : (Rbc D hx b c).PosSemidef :=
  D.L_pos _ (comp_posSemidef (comp_posSemidef (posSemidef_vecMulVec_self_star _) D.T_psd)
    (posSemidef_vecMulVec_self_star _))

omit [Fintype n] [DecidableEq n] in
lemma real_smul_eq (r : ℝ) (M : 𝓜 n) : r • M = (r : ℂ) • M := by
  ext; simp [Complex.real_smul]

/-- `∑_{bc} 𝓛(Ξ_b T Ξ_c) = 𝓛(ΦTΦ) = Y`. -/
lemma sum_Rbc : ∑ b, ∑ c, Rbc D hx b c =
    D.L (comp (comp (coordOf hx).phi D.T) (coordOf hx).phi) := by
  unfold Coord.phi Rbc
  rw [comp_sum_left, comp_sum_left, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [comp_sum_right, map_sum]

/-- `∑_{bc} (d_b + d_c) 𝓛(Ξ_b T Ξ_c) = 𝓛(Ξ(D) T Φ + Φ T Ξ(D))`. -/
lemma sum_Rbc_d : ∑ b, ∑ c, ((coordOf hx).d b + (coordOf hx).d c) • Rbc D hx b c =
    D.L (comp (comp (∑ a, (((coordOf hx).d a : ℝ) : ℂ) • (coordOf hx).atom a) D.T)
        (coordOf hx).phi +
      comp (comp (coordOf hx).phi D.T) (∑ a, (((coordOf hx).d a : ℝ) : ℂ) • (coordOf hx).atom a))
    := by
  unfold Coord.phi Rbc
  simp only [comp_sum_left, comp_sum_right, comp_smul_left, comp_smul_right, map_add, map_sum]
  simp only [← real_smul_eq, map_smul, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
  · simp only [map_sum, Finset.smul_sum]; rw [Finset.sum_comm]

/-- `Q' = ∑_{bc} (d_b + d_c) 𝓛(Ξ_b T Ξ_c) ⪯ 𝓛(D_R)`. -/
lemma LDR_sub_psd :
    (D.L (comp (comp R D.T) (coordOf hx).phi + comp (comp (coordOf hx).phi D.T) R) -
      ∑ b, ∑ c, ((coordOf hx).d b + (coordOf hx).d c) • Rbc D hx b c).PosSemidef := by
  rw [sum_Rbc_d, ← map_sub]
  refine D.L_pos _ ?_
  set S := ∑ a, (((coordOf hx).d a : ℝ) : ℂ) • (coordOf hx).atom a
  have hRS := coordOf_le hx
  set F := (coordOf hx).phi
  have hF : F.PosSemidef := by simp only [F]; rw [coordOf_phi hx]; exact hx.psd
  have e : comp (comp R D.T) F + comp (comp F D.T) R - (comp (comp S D.T) F + comp (comp F D.T) S)
      = comp (comp (R - S) D.T) F + comp (comp F D.T) (R - S) := by
    rw [comp_sub_left, comp_sub_left, comp_sub_right]; abel
  rw [e]
  exact (comp_posSemidef (comp_posSemidef hRS D.T_psd) hF).add
    (comp_posSemidef (comp_posSemidef hF D.T_psd) hRS)

/-- The weight `(d_b + d_c)/(d_a + d_b + d_c)`, i.e. `(D₂+D₃)/H`. -/
noncomputable def wt (s t u : ℝ) : ℝ := (t + u) / (s + t + u)

lemma W_single_W (a : n × n) :
    Wmat (coordOf hx) * single a a 1 * (Wmat (coordOf hx))ᴴ = (coordOf hx).atom a := by
  ext x y
  simp only [Wmat, Coord.atom, Matrix.mul_apply, single_apply, vecMulVec_apply,
    conjTranspose_apply, of_apply, mul_ite, mul_one, mul_zero, ite_and, Pi.star_apply]
  simp [Finset.sum_ite_eq, ite_mul]

/-- `(1/n) ∑_r ⟨(I⊗W)^*μ^*e_r, (X ⊗ E_aa)(I⊗W)^*μ^*e_r⟩ = ℓ(X ⊗ Ξ_a)`. -/
lemma sum_qf_single (X : 𝓜 n) (a : n × n) :
    ∑ r, (1 / (Fintype.card n : ℝ)) * qf (X ⊗ₖ single a a (1 : ℂ)) (testVec (coordOf hx) r) =
      ell (X ⊗ₖ (coordOf hx).atom a) := by
  rw [ell_eq_sum_qf]
  refine sum_congr rfl fun r _ => ?_
  unfold testVec
  rw [← qf_congr_rect, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, W_single_W]

/-- **Use the parallel sum.** `u(z, x) ≥ ∑_{abc} (d_b+d_c)/(d_a+d_b+d_c) ℓ(𝓛(Ξ_bTΞ_c) ⊗ Ξ_a)`. -/
theorem score_ge_sum {Z Q : 𝓜 n}
    (hZ : (Z - D.L (comp (comp (coordOf hx).phi D.T) (coordOf hx).phi)).PosSemidef)
    (hQ : PosSemidef (Q -
      D.L (comp (comp R D.T) (coordOf hx).phi + comp (comp (coordOf hx).phi D.T) R))) :
    ∑ a, ∑ b, ∑ c, wt ((coordOf hx).d a) ((coordOf hx).d b) ((coordOf hx).d c) *
      ell (Rbc D hx b c ⊗ₖ (coordOf hx).atom a) ≤ score (Z, Q) (P, R) := by
  set cx := coordOf hx
  set Y' : 𝓜 n := ∑ b : n × n, ∑ c : n × n, Rbc D hx b c
  set Q' : 𝓜 n := ∑ b : n × n, ∑ c : n × n, (cx.d b + cx.d c) • Rbc D hx b c
  have hY' : Y'.PosSemidef := posSemidef_sum _ fun b _ => posSemidef_sum _ fun c _ =>
    Rbc_psd D hx b c
  have hQ' : Q'.PosSemidef := posSemidef_sum _ fun b _ => posSemidef_sum _ fun c _ => by
    rw [real_smul_eq]
    exact (Rbc_psd D hx b c).smul (by
      have := cx.d_pos b; have := cx.d_pos c
      exact_mod_cast (add_pos (cx.d_pos b) (cx.d_pos c)).le)
  have hQQ' : (Q - Q').PosSemidef := by
    have := hQ.add (LDR_sub_psd D hx)
    rwa [sub_add_sub_cancel] at this
  have hZY : (Z - Y').PosSemidef := by simp only [Y']; rw [sum_Rbc]; exact hZ
  have hdinv := dinv_posSemidef cx
  have hQd : (Q ⊗ₖ dinv cx).PosSemidef := by
    have := hQQ'.add hQ'; rw [sub_add_cancel] at this; exact this.kronecker hdinv
  -- the atoms of the commutative algebra
  set H : (n × n) × (n × n) × (n × n) → Matrix ((n × n) × (n × n)) ((n × n) × (n × n)) ℂ :=
    fun k => Rbc D hx k.2.1 k.2.2 ⊗ₖ single k.1 k.1 1
  set q : (n × n) × (n × n) × (n × n) → ℝ := fun k => (cx.d k.2.1 + cx.d k.2.2) / cx.d k.1
  have hH : ∀ k, (H k).PosSemidef := fun k =>
    (Rbc_psd D hx _ _).kronecker (by
      rw [show single k.1 k.1 (1 : ℂ) = vecMulVec (Pi.single k.1 1) (star (Pi.single k.1 1)) by
        ext i j
        by_cases h1 : k.1 = i <;> by_cases h2 : k.1 = j <;>
          simp [single_apply, vecMulVec_apply, Pi.single_apply, h1, h2, eq_comm]]
      exact posSemidef_vecMulVec_self_star _)
  have hP1 : ∑ k, (((1 : ℝ) : ℂ)) • H k = Y' ⊗ₖ (1 : Matrix (n × n) (n × n) ℂ) := by
    rw [← sum_single_one, kron_sum_right', sum_triple]
    simp only [Y', kron_sum_left', Complex.ofReal_one, one_smul, H]
  have hQ1 : ∑ k, ((q k : ℝ) : ℂ) • H k = Q' ⊗ₖ dinv cx := by
    unfold dinv
    rw [← sum_single_eq_diagonal, kron_sum_right', sum_triple]
    simp only [Q', kron_sum_left', H, q]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [real_smul_eq, smul_kronecker, show single a a (((cx.d a)⁻¹ : ℝ) : ℂ) =
      (((cx.d a)⁻¹ : ℝ) : ℂ) • single a a (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
      kronecker_smul, smul_smul, div_eq_mul_inv, Complex.ofReal_mul]
  -- the chain of inequalities, for each test vector
  have hstep : ∀ r, ∑ k, parScalar 1 (q k) * qf (H k) (testVec cx r) ≤
      par (Z ⊗ₖ (1 : Matrix (n × n) (n × n) ℂ)) (Q ⊗ₖ dinv cx) (testVec cx r) := by
    intro r
    have h1 := par_sum_ge H hH (fun _ => 1) q (fun _ => zero_le_one)
      (fun k => div_nonneg (add_pos (cx.d_pos _) (cx.d_pos _)).le (cx.d_pos _).le) (testVec cx r)
    rw [hP1, hQ1] at h1
    refine h1.trans ((par_mono_right (hY'.kronecker PosSemidef.one) (hQ'.kronecker hdinv) ?_
      _).trans
      (par_mono_left (hY'.kronecker PosSemidef.one) hQd ?_ _))
    · rw [← sub_kron]; exact hQQ'.kronecker hdinv
    · rw [← sub_kron]; exact hZY.kronecker PosSemidef.one
  have hw : ∀ k, parScalar 1 (q k) = wt (cx.d k.1) (cx.d k.2.1) (cx.d k.2.2) := by
    intro k
    simp only [parScalar, q, wt]
    have := cx.d_pos k.1; have := cx.d_pos k.2.1; have := cx.d_pos k.2.2
    field_simp
    ring
  rw [score_eq_sum hx]
  calc ∑ a, ∑ b, ∑ c, wt (cx.d a) (cx.d b) (cx.d c) * ell (Rbc D hx b c ⊗ₖ cx.atom a)
      = ∑ k, wt (cx.d k.1) (cx.d k.2.1) (cx.d k.2.2) *
          ∑ r, 1 / (Fintype.card n : ℝ) * qf (H k) (testVec cx r) := by
        rw [sum_triple]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
        rw [sum_qf_single hx]
    _ = ∑ r, 1 / (Fintype.card n : ℝ) * ∑ k, parScalar 1 (q k) * qf (H k) (testVec cx r) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun r _ => sum_congr rfl fun k _ => ?_
        rw [hw k]; ring
    _ ≤ _ := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hstep r) (by positivity)

end ParallelStep

/-! ### Grouping the atoms into spectral blocks -/

omit [Fintype n] [DecidableEq n] in
/-- Regrouping a trilinear sum over rank-one atoms into spectral blocks. -/
lemma triple_group {ι : Type*} [Fintype ι] (d : ι → ℝ) (A : ι → 𝓜 n)
    (G : (𝓜 n) → (𝓜 n) → (𝓜 n) → ℝ)
    (h1 : ∀ (s : Finset ι) Y Z, G (∑ a ∈ s, A a) Y Z = ∑ a ∈ s, G (A a) Y Z)
    (h2 : ∀ (s : Finset ι) X Z, G X (∑ a ∈ s, A a) Z = ∑ a ∈ s, G X (A a) Z)
    (h3 : ∀ (s : Finset ι) X Y, G X Y (∑ a ∈ s, A a) = ∑ a ∈ s, G X Y (A a))
    (w : ℝ → ℝ → ℝ → ℝ) :
    ∑ a, ∑ b, ∑ c, w (d a) (d b) (d c) * G (A a) (A b) (A c) =
      ∑ s ∈ univ.image d, ∑ t ∈ univ.image d, ∑ u ∈ univ.image d, w s t u *
        G (∑ a ∈ univ.filter (d · = s), A a) (∑ a ∈ univ.filter (d · = t), A a)
          (∑ a ∈ univ.filter (d · = u), A a) := by
  set B : ℝ → 𝓜 n := fun s => ∑ a ∈ univ.filter (d · = s), A a
  have s1 : ∀ a b, ∑ c, w (d a) (d b) (d c) * G (A a) (A b) (A c) =
      ∑ u ∈ univ.image d, w (d a) (d b) u * G (A a) (A b) (B u) := by
    intro a b
    rw [sum_group d fun u c => w (d a) (d b) u * G (A a) (A b) (A c)]
    refine sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, ← h3]
  have s2 : ∀ a, ∑ b, ∑ u ∈ univ.image d, w (d a) (d b) u * G (A a) (A b) (B u) =
      ∑ t ∈ univ.image d, ∑ u ∈ univ.image d, w (d a) t u * G (A a) (B t) (B u) := by
    intro a
    rw [sum_group d fun t b => ∑ u ∈ univ.image d, w (d a) t u * G (A a) (A b) (B u)]
    refine sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, ← h2]
  simp_rw [s1, s2]
  rw [sum_group d fun s a => ∑ t ∈ univ.image d, ∑ u ∈ univ.image d,
    w s t u * G (A a) (B t) (B u)]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, ← h1]

section Blocks

variable (D : CompData n) {P R : 𝓜 n} (hx : PairHyp P R)

/-- `r` on spectral blocks: `r(s,t,u) = t(Ξ_s(I) 𝓛(Ξ_t T Ξ_u)(I))`. -/
noncomputable def rblk (s t u : ℝ) : ℝ :=
  tpair (D.L (comp (comp ((coordOf hx).block t) D.T) ((coordOf hx).block u)))
    ((coordOf hx).block s)

/-- The rank-one sum of `score_ge_sum` regrouped into spectral blocks. -/
lemma sum_eq_blocks :
    ∑ a, ∑ b, ∑ c, wt ((coordOf hx).d a) ((coordOf hx).d b) ((coordOf hx).d c) *
      ell (Rbc D hx b c ⊗ₖ (coordOf hx).atom a) =
    ∑ s ∈ univ.image (coordOf hx).d, ∑ t ∈ univ.image (coordOf hx).d,
      ∑ u ∈ univ.image (coordOf hx).d, wt s t u * rblk D hx s t u := by
  have := triple_group (coordOf hx).d (coordOf hx).atom
    (fun X Y Z => ell (D.L (comp (comp Y D.T) Z) ⊗ₖ X))
    (fun s Y Z => by simp only [kron_sum_right, ell_sum])
    (fun s X Z => by simp only [comp_sum_left, map_sum, kron_sum_left, ell_sum])
    (fun s X Y => by simp only [comp_sum_right, map_sum, kron_sum_left, ell_sum]) wt
  refine this.trans (sum_congr rfl fun s _ => sum_congr rfl fun t _ => sum_congr rfl
    fun u _ => ?_)
  unfold rblk
  rw [← ell_kron_isSA _ _ ((coordOf hx).block_isHermitian s) ((coordOf hx).isSA_block s)]
  rfl

end Blocks

/-! ### The resolvent data and `r ≤ p` -/

section Resolvent

lemma block_psd {ι : Type*} [Fintype ι] (x : Coord n ι) (s : ℝ) : (x.block s).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _

variable (D : CompData n) {P R : 𝓜 n} (hx : PairHyp P R)

/-- The spectral values of `D_x`. -/
abbrev Kap : Type := ↥(univ.image (coordOf hx).d)

noncomputable instance : Fintype (Kap hx) := Finset.fintypeCoeSort _

/-- **Lemma 2.2 data.** `κ` = spectral values of `D_x`, `Ψ_s = V₀ ∘ Φ_s ∘ V₀^*`. -/
noncomputable def rdata (hunit : ofChoi P 1 = 1) :
    ResolventData n (Kap hx) where
  Ψ k := D.V0 ∘ₗ ofChoi ((coordOf hx).block k.1) ∘ₗ D.V0adj
  d k := k.1
  pos k A hA := D.V0_pos _ (isPositiveMap_ofChoi (block_psd _ _) _ (D.V0adj_pos _ hA))
  selfAdj k A C := by
    simp only [LinearMap.comp_apply]
    rw [D.V0_adj, isHSSelfAdjoint_of_isSA (Coord.isSA_block _ _), D.V0_adj']
  unital := by
    simp only [LinearMap.comp_apply, D.V0adj_one]
    rw [Finset.sum_coe_sort (univ.image (coordOf hx).d)
        (fun s => D.V0 (ofChoi ((coordOf hx).block s) 1)), ← map_sum, ← LinearMap.sum_apply,
      ← ofChoi_sum, ← Coord.phi_eq_sum_block, coordOf_phi hx, hunit, D.V0_one]
  d_pos k := by
    obtain ⟨i, -, hi⟩ := mem_image.mp k.2
    rw [← hi]; exact (coordOf hx).d_pos i

/-- **`r ≤ p`.** From `V₀^*V₀ ⪰ T` and `V₀^*V₀(Γ(I)) ⪰ 𝓛(Γ)(I)`. -/
lemma rblk_le_p (hunit : ofChoi P 1 = 1) (a b c : Kap hx) :
    rblk D hx a.1 b.1 c.1 ≤ (rdata D hx hunit).p a b c := by
  set B : ℝ → 𝓜 n := (coordOf hx).block
  have hB : ∀ s, (B s).PosSemidef := block_psd _
  set Γ := comp (comp (B b.1) D.T) (B c.1)
  have hΓ : Γ.PosSemidef := comp_posSemidef (comp_posSemidef (hB _) D.T_psd) (hB _)
  set Y := ofChoi (B b.1) (D.V0adj (D.V0 (ofChoi (B c.1) 1)))
  have hW : (D.V0adj (D.V0 Y) - ofChoi (D.L Γ) 1).PosSemidef := by
    have h1 : (Y - ofChoi Γ 1).PosSemidef := by
      have := isPositiveMap_ofChoi (hB b.1) _
        (D.hT _ (isPositiveMap_ofChoi (hB c.1) 1 PosSemidef.one))
      simpa only [Γ, Y, ofChoi_comp, LinearMap.comp_apply, map_sub] using this
    have h2 := D.V0adj_pos _ (D.V0_pos _ h1)
    rw [map_sub, map_sub] at h2
    have := h2.add (D.hL Γ hΓ)
    rwa [sub_add_sub_cancel] at this
  have hA := isPositiveMap_ofChoi (hB a.1) 1 PosSemidef.one
  have key := trace_mul_nonneg hA hW
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at key
  unfold rblk ResolventData.p ResolventData.M tpair
  have e : ((rdata D hx hunit).Ψ a 1 * (rdata D hx hunit).Ψ b ((rdata D hx hunit).Ψ c 1)).trace
      = (ofChoi (B a.1) 1 * D.V0adj (D.V0 Y)).trace := by
    simp only [rdata, LinearMap.comp_apply, D.V0adj_one]
    have hh := (D.V0_pos _ hA).isHermitian.eq
    conv_lhs => rw [← hh]
    rw [D.V0_adj', hA.isHermitian.eq]
  rw [e, Matrix.trace_mul_comm]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

/-- `∑_{stu} r(s,t,u) = m(Y)`. -/
lemma sum_rblk (hunit : ofChoi P 1 = 1) :
    ∑ s ∈ univ.image (coordOf hx).d, ∑ t ∈ univ.image (coordOf hx).d,
      ∑ u ∈ univ.image (coordOf hx).d, rblk D hx s t u =
    (ofChoi (D.L (comp (comp P D.T) P)) 1).trace.re / Fintype.card n := by
  unfold rblk
  simp only [← tpair_sum_left, ← map_sum, ← comp_sum_right, ← comp_sum_left]
  rw [← tpair_sum_right, ← Coord.phi_eq_sum_block, coordOf_phi hx]
  unfold tpair
  rw [hunit, Matrix.mul_one]

end Resolvent

/-! ### The competing pair -/

section Final

variable (D : CompData n) {P R : 𝓜 n} (hx : PairHyp P R)

lemma wt_nonneg_le_one {s t u : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) :
    0 ≤ wt s t u ∧ wt s t u ≤ 1 := by
  unfold wt
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- **§2.3, `u(z, x) ≥ r(F) ≥ p(F) − (1 − m(Y))`.** For `x = (Φ, R)` with `Φ(I) = I` and a
competitor `z = (Z, Q)` with `Z ⪰ 𝓛(ΦTΦ)` and `Q ⪰ 𝓛(RTΦ + ΦTR)`, the score is bounded below
by the outer resolvent functional `p((D₂+D₃)/H)` of Lemma 2.2 minus the defect `1 − m(Y)`. -/
theorem score_ge_outer [Nonempty n] (hunit : ofChoi P 1 = 1) {Z Q : 𝓜 n}
    (hZ : (Z - D.L (comp (comp P D.T) P)).PosSemidef)
    (hQ : (Q - D.L (comp (comp R D.T) P + comp (comp P D.T) R)).PosSemidef) :
    (rdata D hx hunit).outer -
        (1 - (ofChoi (D.L (comp (comp P D.T) P)) 1).trace.re / Fintype.card n) ≤
      score (Z, Q) (P, R) := by
  set RD := rdata D hx hunit
  have hZ' : (Z - D.L (comp (comp (coordOf hx).phi D.T) (coordOf hx).phi)).PosSemidef := by
    rw [coordOf_phi hx]; exact hZ
  have hQ' : PosSemidef (Q -
      D.L (comp (comp R D.T) (coordOf hx).phi + comp (comp (coordOf hx).phi D.T) R)) := by
    rw [coordOf_phi hx]; exact hQ
  have hu := score_ge_sum D hx hZ' hQ'
  rw [sum_eq_blocks] at hu
  refine le_trans ?_ hu
  rw [← sum_rblk D hx hunit, ← RD.p_total]
  -- pass to sums over `κ`
  have hk : ∀ f : ℝ → ℝ → ℝ → ℝ, ∑ s ∈ univ.image (coordOf hx).d,
      ∑ t ∈ univ.image (coordOf hx).d, ∑ u ∈ univ.image (coordOf hx).d, f s t u =
      ∑ a : Kap hx, ∑ b : Kap hx, ∑ c : Kap hx, f a.1 b.1 c.1 := fun f => by
    rw [← Finset.sum_coe_sort]
    refine sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort]
    refine sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_coe_sort]
  rw [hk, hk fun s t u => wt s t u * rblk D hx s t u]
  unfold ResolventData.outer
  rw [← sub_nonneg]
  have e : ∀ a b c : Kap hx, RD.p a b c * ((RD.d b + RD.d c) / (RD.d a + RD.d b + RD.d c)) =
      wt a.1 b.1 c.1 * RD.p a b c := fun a b c => by rw [mul_comm]; rfl
  simp only [e]
  have : ∑ a : Kap hx, ∑ b : Kap hx, ∑ c : Kap hx, wt a.1 b.1 c.1 * rblk D hx a.1 b.1 c.1 -
      (∑ a : Kap hx, ∑ b : Kap hx, ∑ c : Kap hx, wt a.1 b.1 c.1 * RD.p a b c -
        (∑ a : Kap hx, ∑ b : Kap hx, ∑ c : Kap hx, RD.p a b c -
          ∑ a : Kap hx, ∑ b : Kap hx, ∑ c : Kap hx, rblk D hx a.1 b.1 c.1)) =
      ∑ a : Kap hx, ∑ b : Kap hx, ∑ c : Kap hx,
        (1 - wt a.1 b.1 c.1) * (RD.p a b c - rblk D hx a.1 b.1 c.1) := by
    simp only [← Finset.sum_sub_distrib, sub_mul, mul_sub, one_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    ring
  rw [this]
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_
  have hw := wt_nonneg_le_one (RD.d_pos a) (RD.d_pos b) (RD.d_pos c)
  exact mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr (rblk_le_p D hx hunit a b c))

/-- **§2.3 (Theorem 2.1, competing pair).** With `m(Y) = t(𝓛(ΦTΦ)(I))`:
`u(z, x) > 1/2` when `m(Y) ≥ 11/12`, and `u(z, x) > 53/96` when `m(Y) ≥ 31/32`. -/
theorem competing_pair [Nonempty n] (hx : PairHyp P R) (hunit : ofChoi P 1 = 1) {Z Q : 𝓜 n}
    (hZ : (Z - D.L (comp (comp P D.T) P)).PosSemidef)
    (hQ : (Q - D.L (comp (comp R D.T) P + comp (comp P D.T) R)).PosSemidef) :
    (11 / 12 ≤ (ofChoi (D.L (comp (comp P D.T) P)) 1).trace.re / Fintype.card n →
        1 / 2 < score (Z, Q) (P, R)) ∧
      (31 / 32 ≤ (ofChoi (D.L (comp (comp P D.T) P)) 1).trace.re / Fintype.card n →
        53 / 96 < score (Z, Q) (P, R)) :=
  Choi.final_estimate le_rfl (score_ge_outer D hx hunit hZ hQ)
    (rdata D hx hunit).resolvent_outer.2

end Final

end Papers.LowTotalDegree.ChoiMap
