module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# What the Euclidean code tensor records (`tensor-stability`, revised Appendix H)

Source: revised `tensor-stability.tex`, Appendix H: "The Gaussian formula" (the evaluation code),
Proposition H.1 (`prop:triangle`, a triangle and a common label), "The norm-sensitive version",
and "Why composition matters" (the Werner–Holevo channel).

## Conventions

`N(Φ) = max_{‖u‖=‖v‖=1} ⟨u, Φ(vv*) u⟩` is the maximum product overlap. `IsMaxOverlap Φ c` says
that every unit pair has overlap at most `c` and some unit pair attains `c`, i.e. `N(Φ) = c`.

## Main results

* `eval_code_cut`, `eval_code_cut_redundant` — `min(s,k) + min(q−s,k) − k = min(s,q−s,k,q−k)`,
  and `q − k` is redundant for `q ≥ 2d + 1`.
* `price_eq`, `adelic_price_eq` — the price identities of Prop H.1 and the norm-sensitive version.
* `flatD₁`, …, `flatT₃` — every one-leg flattening of `D` and `T` has orthonormal rows, so both
  tensors have all singular values `1` on every cut.
* `phiD_eq`, `phiT_apply` — the Kraus channels of Prop H.1: `Φ_D` deletes off-diagonal entries and
  `Φ_T(X) = I_h/h ⊗ tr₁ X`; both are unital and Hilbert–Schmidt self-adjoint (`*_selfAdj`).
* `phiD_maxOverlap`, `phiT_maxOverlap` — **Prop H.1**: `N(Φ_D) = 1`, `N(Φ_T) = 1/h`.
* `wh_tensor_omega` — `(W ⊗ W)(Ω) = ((n−2)I + nΩ)/(4n)`, i.e. `(I/3 + Ω)/4` for `n = 3`.
* `wh_maxOverlap` — `N(W) = 1/2` (`n ≥ 2`).
* `wh_tensor_norm` — the largest value of `⟨u, (W⊗W)(Ω) u⟩` is `(n−1)/(2n)`, attained at the
  maximally entangled `ω` with `Ω = ωω*`.
* `wh_not_multiplicative` — for `n = 3`: `N(W) = 1/2` but `⟨ω, (W⊗W)(ωω*) ω⟩ = 1/3 > 1/4`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.AppendixH

open Matrix Finset

/-! ### The evaluation code -/

/-- `log_q r_C(S) = min(s,k) + min(q−s,k) − k = min(s, q−s, k, q−k)` for `s, k ≤ q`
(as integers). -/
theorem eval_code_cut {q s k : ℕ} (hs : s ≤ q) (hk : k ≤ q) :
    (min s k : ℤ) + min (q - s : ℕ) k - k = min (min s (q - s : ℕ)) (min k (q - k : ℕ)) := by
  omega

/-- For `q ≥ 2d + 1` and `k = d + 1`, the term `q − k` is redundant:
`min(s, q − s) ≤ ⌊q/2⌋ ≤ q − k`. -/
theorem eval_code_cut_redundant {q s d : ℕ} (hs : s ≤ q) (hq : 2 * d + 1 ≤ q) :
    min s (q - s) ≤ q / 2 ∧ q / 2 ≤ q - (d + 1) := by
  omega

/-! ### Prices -/

/-- The common label of `D` costs `(p/2) log₂(h²)`, the three wires of `T` cost `p log₂ h`. -/
theorem price_eq (p h : ℝ) :
    p / 2 * Real.logb 2 (h ^ 2) = p * Real.logb 2 h := by
  rw [Real.logb_pow]; ring

/-- The norm-sensitive version: `(p/2 + λ/2) ln h² = (p + 3λ/2) ln h − (λ/2) ln h`. -/
theorem adelic_price_eq (p lam h : ℝ) :
    (p / 2 + lam / 2) * Real.log (h ^ 2) =
      (p + 3 * lam / 2) * Real.log h - lam / 2 * Real.log h := by
  rw [Real.log_pow]; push_cast; ring

/-! ### Flattenings of `D` and `T` -/

variable {h : ℕ}

/-- `D = ∑_{a,b} e_{ab} ⊗ e_{ab} ⊗ e_{ab}`. -/
def tD (x y z : Fin h × Fin h) : ℝ := if y = x ∧ z = x then 1 else 0

/-- `T = h^{-1/2} ∑_{a,b,c} e_{ab} ⊗ e_{cb} ⊗ e_{ac}`. -/
noncomputable def tT (x y z : Fin h × Fin h) : ℝ :=
  if y.2 = x.2 ∧ z.1 = x.1 ∧ z.2 = y.1 then 1 / Real.sqrt h else 0

/-- Leg-1 flattening of `D` has orthonormal rows. -/
theorem flatD₁ (x x' : Fin h × Fin h) :
    ∑ y, ∑ z, tD x y z * tD x' y z = if x = x' then 1 else 0 := by
  simp only [tD]
  by_cases hx : x = x'
  · subst hx; simp [ite_and]
  · simp [ite_and, hx, Ne.symm hx]

/-- Leg-2 flattening of `D` has orthonormal rows. -/
theorem flatD₂ (y y' : Fin h × Fin h) :
    ∑ x, ∑ z, tD x y z * tD x y' z = if y = y' then 1 else 0 := by
  simp only [tD]
  by_cases hy : y = y'
  · subst hy; simp [ite_and]
  · simp [ite_and, hy]

/-- Leg-3 flattening of `D` has orthonormal rows. -/
theorem flatD₃ (z z' : Fin h × Fin h) :
    ∑ x, ∑ y, tD x y z * tD x y z' = if z = z' then 1 else 0 := by
  simp only [tD]
  by_cases hz : z = z'
  · subst hz; simp [ite_and]
  · simp [ite_and, hz]

lemma h_inv_sqrt (hh : 0 < h) : (h : ℝ) * ((Real.sqrt h)⁻¹ * (Real.sqrt h)⁻¹) = 1 := by
  have : (0 : ℝ) < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast hh)
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- Leg-1 flattening of `T` has orthonormal rows. -/
theorem flatT₁ (hh : 0 < h) (x x' : Fin h × Fin h) :
    ∑ y, ∑ z, tT x y z * tT x' y z = if x = x' then 1 else 0 := by
  simp only [tT, Fintype.sum_prod_type, mul_ite, ite_mul, zero_mul, mul_zero, ite_and]
  simp [h_inv_sqrt hh]
  obtain ⟨a, b⟩ := x; obtain ⟨a', b'⟩ := x'
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Leg-2 flattening of `T` has orthonormal rows. -/
theorem flatT₂ (hh : 0 < h) (y y' : Fin h × Fin h) :
    ∑ x, ∑ z, tT x y z * tT x y' z = if y = y' then 1 else 0 := by
  simp only [tT, Fintype.sum_prod_type, mul_ite, ite_mul, zero_mul, mul_zero, ite_and]
  simp [h_inv_sqrt hh]
  obtain ⟨a, b⟩ := y; obtain ⟨a', b'⟩ := y'
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Leg-3 flattening of `T` has orthonormal rows. -/
theorem flatT₃ (hh : 0 < h) (z z' : Fin h × Fin h) :
    ∑ x, ∑ y, tT x y z * tT x y z' = if z = z' then 1 else 0 := by
  simp only [tT, Fintype.sum_prod_type, mul_ite, ite_mul, zero_mul, mul_zero, ite_and]
  simp [h_inv_sqrt hh]
  obtain ⟨a, b⟩ := z; obtain ⟨a', b'⟩ := z'
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

/-! ### The channels of Proposition H.1 -/

open scoped Kronecker

/-- `Φ_D` with Kraus operators `|ab⟩⟨ab|`. -/
noncomputable def phiD (X : Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ) :
    Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ :=
  ∑ x, single x x 1 * X * (single x x (1 : ℂ))ᴴ

/-- The Kraus operator `K_{ac} = h^{-1/2} |a⟩⟨c| ⊗ I_h` of `Φ_T`, entrywise:
`(K_{ac})_{(a₁,b₁),(c₁,b₂)} = h^{-1/2} [a₁ = a][c₁ = c][b₁ = b₂]`. -/
noncomputable def kT (a c : Fin h) : Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ :=
  of fun x y => if x.1 = a ∧ y.1 = c ∧ x.2 = y.2 then ((1 / Real.sqrt h : ℝ) : ℂ) else 0

/-- `Φ_T` with Kraus operators `K_{ac}`. -/
noncomputable def phiT (X : Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ) :
    Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ :=
  ∑ a, ∑ c, kT a c * X * (kT a c)ᴴ

/-- `Φ_D` deletes off-diagonal entries. -/
theorem phiD_eq (X : Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ) :
    phiD X = diagonal fun x => X x x := by
  ext y y'
  simp [phiD, Matrix.sum_apply, single_apply, diagonal_apply, ite_and]

/-- The entries of `Φ_T`: `Φ_T(X)_{(a,b),(a',b')} = [a = a'] h⁻¹ ∑_c X_{(c,b),(c,b')}`, i.e.
`Φ_T(X) = I_h/h ⊗ tr₁ X`. -/
theorem phiT_apply (hh : 0 < h) (X : Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ) (a b a' b' : Fin h) :
    phiT X (a, b) (a', b') = if a = a' then (1 / (h : ℂ)) * ∑ c, X (c, b) (c, b') else 0 := by
  have hs : ((Real.sqrt h : ℂ))⁻¹ ^ 2 = (h : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  simp only [phiT, kT, one_div, Complex.ofReal_inv, ite_and, mul_assoc, Matrix.sum_apply,
    Matrix.mul_apply, of_apply, conjTranspose_apply, RCLike.star_def, apply_ite (starRingEnd ℂ),
    map_inv₀, Complex.conj_ofReal, map_zero, mul_ite, mul_zero, sum_ite_irrel,
    Fintype.sum_prod_type, sum_ite_eq, mem_univ, ↓reduceIte, sum_const_zero, sum_ite_eq', ite_mul,
    zero_mul]
  by_cases ha : a = a'
  · subst ha; simp only [ite_true]
    rw [← hs, Finset.mul_sum]
    refine sum_congr rfl fun c _ => ?_
    ring
  · simp [ha]


/-! ### Product overlaps -/

section Overlap

variable {ι : Type*} [Fintype ι]

/-- `⟨u, Φ(vv*) u⟩`. -/
noncomputable def ov (Φ : Matrix ι ι ℂ → Matrix ι ι ℂ) (u v : ι → ℂ) : ℝ :=
  (star u ⬝ᵥ (Φ (vecMulVec v (star v)) *ᵥ u)).re

/-- A unit vector. -/
def IsUnitVec (u : ι → ℂ) : Prop := ∑ x, Complex.normSq (u x) = 1

/-- `N(Φ) = c`: every unit pair has overlap at most `c`, and some unit pair attains it. -/
def IsMaxOverlap (Φ : Matrix ι ι ℂ → Matrix ι ι ℂ) (c : ℝ) : Prop :=
  (∀ u v, IsUnitVec u → IsUnitVec v → ov Φ u v ≤ c) ∧
    ∃ u v, IsUnitVec u ∧ IsUnitVec v ∧ ov Φ u v = c

/-- Cauchy–Schwarz: `|∑_b conj(p_b) q_b|² ≤ (∑|p_b|²)(∑|q_b|²)`. -/
lemma normSq_sum_le {κ : Type*} [Fintype κ] (p q : κ → ℂ) :
    Complex.normSq (∑ b, star (p b) * q b) ≤
      (∑ b, Complex.normSq (p b)) * ∑ b, Complex.normSq (q b) := by
  have h1 : ‖∑ b, star (p b) * q b‖ ≤ ∑ b, ‖p b‖ * ‖q b‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun b _ => ?_))
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun b => ‖p b‖) (fun b => ‖q b‖)
  have h3 : ‖∑ b, star (p b) * q b‖ ^ 2 ≤ (∑ b, ‖p b‖ * ‖q b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  simp only [Complex.normSq_eq_norm_sq] at *
  linarith

lemma unit_single [DecidableEq ι] (x₀ : ι) : IsUnitVec (Pi.single x₀ (1 : ℂ)) := by
  simp [IsUnitVec, Pi.single_apply, apply_ite Complex.normSq]

end Overlap

/-- `⟨u, Φ_D(vv*) u⟩ = ∑_x |u_x|²|v_x|²`. -/
lemma ov_phiD (u v : Fin h × Fin h → ℂ) :
    ov phiD u v = ∑ x, Complex.normSq (u x) * Complex.normSq (v x) := by
  rw [ov, phiD_eq]
  simp only [dotProduct, mulVec, diagonal_apply, vecMulVec_apply, Pi.star_apply, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Complex.normSq_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **Proposition H.1, `N(Φ_D) = 1`.** -/
theorem phiD_maxOverlap (hh : 0 < h) : IsMaxOverlap (phiD (h := h)) 1 := by
  refine ⟨fun u v hu hv => ?_, ?_⟩
  · rw [ov_phiD]
    calc ∑ x, Complex.normSq (u x) * Complex.normSq (v x) ≤ ∑ x, Complex.normSq (u x) * 1 := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
          rw [← hv]
          exact single_le_sum (f := fun y => Complex.normSq (v y))
            (fun y _ => Complex.normSq_nonneg _) (mem_univ x)
      _ = 1 := by simp only [mul_one]; exact hu
  · classical
    let x₀ : Fin h × Fin h := (⟨0, hh⟩, ⟨0, hh⟩)
    refine ⟨Pi.single x₀ 1, Pi.single x₀ 1, unit_single x₀, unit_single x₀, ?_⟩
    rw [ov_phiD]
    simp [Pi.single_apply, apply_ite Complex.normSq]

/-- `⟨u, Φ_T(vv*) u⟩ = h⁻¹ ∑_{a,c} |∑_b conj(u_{ab}) v_{cb}|²`. -/
lemma ov_phiT (hh : 0 < h) (u v : Fin h × Fin h → ℂ) :
    ov phiT u v = (1 / (h : ℝ)) * ∑ a, ∑ c,
      Complex.normSq (∑ b, star (u (a, b)) * v (c, b)) := by
  set M := phiT (vecMulVec v (star v)) with hM
  have hent : ∀ a b a' b', M (a, b) (a', b') =
      if a = a' then (1 / (h : ℂ)) * ∑ c, v (c, b) * star (v (c, b')) else 0 := by
    intro a b a' b'
    rw [hM, phiT_apply hh]
    simp only [vecMulVec_apply, Pi.star_apply]
  have hC : star u ⬝ᵥ (M *ᵥ u) = (1 / (h : ℂ)) * ∑ a, ∑ c,
      (∑ b, star (u (a, b)) * v (c, b)) * star (∑ b, star (u (a, b)) * v (c, b)) := by
    have hrow : ∀ a b, ∑ a', ∑ b', M (a, b) (a', b') * u (a', b') =
        ∑ b', (1 / (h : ℂ)) * (∑ c, v (c, b) * star (v (c, b'))) * u (a, b') := by
      intro a b
      rw [Finset.sum_eq_single a]
      · exact sum_congr rfl fun b' _ => by rw [hent, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      · intro a' _ ha'
        exact sum_eq_zero fun b' _ => by
          rw [hent, ite_eq_right_iff.mpr (fun h => absurd h.symm ha'), zero_mul]
      · simp
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, hrow, Pi.star_apply, star_sum, star_mul,
      star_star]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun b' _ => ?_
    refine sum_congr rfl fun c _ => ?_
    ring
  rw [ov, hC]
  simp only [RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_sum, one_div]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Proposition H.1, `N(Φ_T) = 1/h`.** -/
theorem phiT_maxOverlap (hh : 0 < h) : IsMaxOverlap (phiT (h := h)) (1 / h) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  refine ⟨fun u v hu hv => ?_, ?_⟩
  · rw [ov_phiT hh]
    have hb : ∑ a, ∑ c, Complex.normSq (∑ b, star (u (a, b)) * v (c, b)) ≤ 1 := by
      calc ∑ a, ∑ c, Complex.normSq (∑ b, star (u (a, b)) * v (c, b))
          ≤ ∑ a, ∑ c, (∑ b, Complex.normSq (u (a, b))) * ∑ b, Complex.normSq (v (c, b)) :=
            sum_le_sum fun a _ => sum_le_sum fun c _ => normSq_sum_le _ _
        _ = (∑ x, Complex.normSq (u x)) * ∑ x, Complex.normSq (v x) := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul_sum]
        _ = 1 := by rw [hu, hv, one_mul]
    calc 1 / (h : ℝ) * _ ≤ 1 / h * 1 := by gcongr
      _ = 1 / h := mul_one _
  · classical
    let x₀ : Fin h × Fin h := (⟨0, hh⟩, ⟨0, hh⟩)
    refine ⟨Pi.single x₀ 1, Pi.single x₀ 1, unit_single x₀, unit_single x₀, ?_⟩
    rw [ov_phiT hh]
    have : ∀ a c : Fin h, Complex.normSq (∑ b,
        star ((Pi.single x₀ (1 : ℂ) : Fin h × Fin h → ℂ) (a, b)) *
        (Pi.single x₀ (1 : ℂ) : Fin h × Fin h → ℂ) (c, b)) =
          if a = x₀.1 ∧ c = x₀.1 then 1 else 0 := by
      intro a c
      simp only [Pi.single_apply, Prod.ext_iff, x₀]
      by_cases ha : a = ⟨0, hh⟩ <;> by_cases hc : c = ⟨0, hh⟩ <;> simp [ha, hc]
    simp only [this, ite_and]
    simp

/-- Both channels are unital. -/
theorem phiD_one : phiD (1 : Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ) = 1 := by
  rw [phiD_eq]; ext x y; simp [diagonal_apply, Matrix.one_apply]

theorem phiT_one (hh : 0 < h) : phiT (1 : Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ) = 1 := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [phiT_apply hh]
  simp only [Matrix.one_apply, Prod.mk.injEq, ite_and]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb, hh']

/-- Hilbert–Schmidt self-adjointness `⟨A, Φ C⟩ = ⟨Φ A, C⟩`, entrywise. -/
def IsHSSelfAdj {ι : Type*} [Fintype ι] (Φ : Matrix ι ι ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ A C, ∑ x, ∑ y, star (A x y) * Φ C x y = ∑ x, ∑ y, star (Φ A x y) * C x y

theorem phiD_selfAdj : IsHSSelfAdj (phiD (h := h)) := by
  intro A C
  simp only [phiD_eq, diagonal_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs with hxy
  · subst hxy; ring
  · simp

lemma sum_blockDiag {A F : Matrix (Fin h × Fin h) (Fin h × Fin h) ℂ} (g : Fin h → Fin h → Fin h → ℂ)
    (hF : ∀ a b a' b', F (a, b) (a', b') = if a = a' then g a b b' else 0) :
    ∑ x, ∑ y, star (A x y) * F x y = ∑ a, ∑ b, ∑ b', star (A (a, b) (a, b')) * g a b b' ∧
    ∑ x, ∑ y, star (F x y) * A x y = ∑ a, ∑ b, ∑ b', star (g a b b') * A (a, b) (a, b') := by
  constructor <;>
  · simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a]
    · exact sum_congr rfl fun b' _ => by rw [hF, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    · intro a' _ ha'
      exact sum_eq_zero fun b' _ => by
        rw [hF, ite_eq_right_iff.mpr (fun h => absurd h.symm ha')]; simp
    · simp

lemma sum4_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ b', ∑ c, f a b b' c = ∑ c, ∑ b, ∑ b', ∑ a, f a b b' c := by
  calc ∑ a, ∑ b, ∑ b', ∑ c, f a b b' c = ∑ b, ∑ a, ∑ b', ∑ c, f a b b' c := Finset.sum_comm
    _ = ∑ b, ∑ b', ∑ a, ∑ c, f a b b' c := sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ b', ∑ c, ∑ a, f a b b' c :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ b', ∑ a, f a b b' c := sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ b', ∑ a, f a b b' c := Finset.sum_comm

theorem phiT_selfAdj (hh : 0 < h) : IsHSSelfAdj (phiT (h := h)) := by
  intro A C
  have hr : star (1 / (h : ℂ)) = 1 / (h : ℂ) := by simp
  rw [(sum_blockDiag _ (fun a b a' b' => phiT_apply hh C a b a' b')).1,
    (sum_blockDiag _ (fun a b a' b' => phiT_apply hh A a b a' b')).2]
  simp only [star_mul, star_sum, hr, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_swap (fun a b b' c => star (A (a, b) (a, b')) * (1 / (h : ℂ) * C (c, b) (c, b')))]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun b' _ =>
    sum_congr rfl fun a _ => ?_
  ring

/-! ### The Werner–Holevo channel -/

section WernerHolevo

variable {n : ℕ}

/-- `W(X) = (tr(X) I − Xᵀ)/2`. -/
noncomputable def wh (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin n) (Fin n) ℂ) - Xᵀ)

/-- `(Φ ⊗ Ψ)(Y)` entrywise, by linearity from `(Φ ⊗ Ψ)(E_{ik} ⊗ E_{jl}) = Φ(E_{ik}) ⊗ Ψ(E_{jl})`. -/
noncomputable def tmap (Φ Ψ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (Y : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  of fun x y => ∑ i, ∑ j, ∑ k, ∑ l,
    Y (i, j) (k, l) * Φ (single i k 1) x.1 y.1 * Ψ (single j l 1) x.2 y.2

/-- The normalized maximally entangled projector `Ω`. -/
noncomputable def omega : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  of fun x y => if x.1 = x.2 ∧ y.1 = y.2 then 1 / (n : ℂ) else 0

lemma wh_single_apply (i k a c : Fin n) :
    wh (single i k (1 : ℂ)) a c =
      (1 / 2 : ℂ) * ((if i = k ∧ a = c then 1 else 0) - (if k = a ∧ i = c then 1 else 0)) := by
  simp only [wh, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, single_apply,
    smul_eq_mul, Matrix.one_apply, ite_and]
  by_cases hik : i = k <;> simp [hik, Matrix.trace] <;> split_ifs <;> simp_all

/-- **`(W ⊗ W)(Ω) = ((n−2)I + nΩ)/(4n)`**; for `n = 3` this is `(I/3 + Ω)/4`. -/
theorem wh_tensor_omega (x y : Fin n × Fin n) :
    tmap wh wh omega x y = (1 / (4 * n : ℂ)) *
      ((n - 2) * (if x = y then 1 else 0) + (if x.1 = x.2 ∧ y.1 = y.2 then 1 else 0)) := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [tmap, omega, of_apply, wh_single_apply, Prod.mk.injEq]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos a).ne'
  simp only [one_div, ite_and, mul_sub, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sub_mul,
    sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_ite_eq', sum_ite_irrel,
    sum_const_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, _root_.mul_inv_rev]
  split_ifs <;> first | ring1 | (exfalso; simp_all)

/-- `⟨u, W(vv*) u⟩ = (‖u‖²‖v‖² − |∑_a u_a v_a|²)/2`. -/
lemma ov_wh (u v : Fin n → ℂ) :
    ov wh u v = ((∑ a, Complex.normSq (u a)) * (∑ a, Complex.normSq (v a)) -
      Complex.normSq (∑ a, u a * v a)) / 2 := by
  have hC : star u ⬝ᵥ (wh (vecMulVec v (star v)) *ᵥ u) =
      (1 / 2 : ℂ) * ((∑ a, star (v a) * v a) * (∑ a, star (u a) * u a) -
        star (∑ a, u a * v a) * (∑ a, u a * v a)) := by
    simp only [wh, dotProduct, mulVec, Matrix.smul_apply, Matrix.sub_apply, transpose_apply,
      Matrix.one_apply, vecMulVec_apply, Matrix.trace, Matrix.diag, Pi.star_apply, smul_eq_mul,
      star_sum, star_mul]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_ite,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
    congr 1
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_; ring
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_; ring
  rw [ov, hC]
  simp only [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

/-- **`N(W) = 1/2`** for `n ≥ 2`. -/
theorem wh_maxOverlap (hn : 2 ≤ n) : IsMaxOverlap (wh (n := n)) (1 / 2) := by
  refine ⟨fun u v hu hv => ?_, ?_⟩
  · rw [ov_wh, hu, hv]
    have := Complex.normSq_nonneg (∑ a, u a * v a)
    linarith
  · classical
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    refine ⟨Pi.single i₁ 1, Pi.single i₀ 1, unit_single i₁, unit_single i₀, ?_⟩
    rw [ov_wh, unit_single i₁, unit_single i₀]
    have : ∑ a, (Pi.single i₁ (1 : ℂ) : Fin n → ℂ) a * (Pi.single i₀ (1 : ℂ) : Fin n → ℂ) a = 0 :=
      sum_eq_zero fun a _ => by
        by_cases ha : a = i₁
        · subst ha; simp [Ne.symm h01]
        · simp [Pi.single_apply, ha]
    rw [this]; simp

/-- The maximally entangled unit vector `ω_{(i,j)} = [i = j]/√n`. -/
noncomputable def omegaVec : Fin n × Fin n → ℂ :=
  fun x => if x.1 = x.2 then ((1 / Real.sqrt n : ℝ) : ℂ) else 0

lemma omega_eq_vecMulVec (hn : 0 < n) : vecMulVec (omegaVec (n := n)) (star omegaVec) = omega := by
  have hs : ((Real.sqrt n : ℂ))⁻¹ * ((Real.sqrt n : ℂ))⁻¹ = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  ext x y
  simp only [vecMulVec_apply, omegaVec, omega, of_apply, Pi.star_apply, ite_and]
  split_ifs <;> simp [hs]

lemma omegaVec_unit (hn : 0 < n) : IsUnitVec (omegaVec (n := n)) := by
  have hs : Complex.normSq ((1 / Real.sqrt n : ℝ) : ℂ) = 1 / n := by
    rw [Complex.normSq_ofReal, one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  simp only [IsUnitVec, omegaVec, Fintype.sum_prod_type, apply_ite Complex.normSq, hs,
    map_zero, Finset.sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- The quadratic form of `(W⊗W)(Ω)`:
`⟨u, (W⊗W)(Ω) u⟩ = ((n−2)‖u‖² + |∑_i u_{ii}|²)/(4n)`. -/
lemma quad_wh_tensor (u : Fin n × Fin n → ℂ) :
    (star u ⬝ᵥ (tmap wh wh omega *ᵥ u)).re =
      ((n - 2) * ∑ x, Complex.normSq (u x) + Complex.normSq (∑ i, u (i, i))) / (4 * n) := by
  have hM : tmap wh wh (omega (n := n)) = of fun x y => (1 / (4 * n : ℂ)) *
      ((n - 2) * (if x = y then 1 else 0) + (if x.1 = x.2 ∧ y.1 = y.2 then 1 else 0)) := by
    ext x y; rw [wh_tensor_omega]; rfl
  have hC : star u ⬝ᵥ (tmap wh wh omega *ᵥ u) = (1 / (4 * n : ℂ)) *
      ((n - 2) * ∑ x, star (u x) * u x + star (∑ i, u (i, i)) * ∑ i, u (i, i)) := by
    rw [hM]
    simp only [dotProduct, mulVec, of_apply, mul_add, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, mem_univ, ite_true, star_sum, Fintype.sum_prod_type, ite_and]
    have hd : ∀ F : Fin n → Fin n → Fin n → Fin n → ℂ, (∑ a, ∑ b, ∑ c, ∑ d,
        if a = b then if c = d then F a b c d else 0 else 0) = ∑ a, ∑ c, F a a c c := by
      intro F
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a (fun b _ hb => sum_eq_zero fun c _ => sum_eq_zero fun d _ => by
        simp [Ne.symm hb]) (by simp)]
      simp only [ite_true]
      exact sum_congr rfl fun c _ => by
        rw [Finset.sum_eq_single c (fun d _ hd => by simp [Ne.symm hd]) (by simp)]; simp
    simp only [Pi.star_apply]
    rw [hd (fun a b c d => star (u (a, b)) * (1 / (4 * (n : ℂ)) * u (c, d)))]
    congr 1
    · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_; ring
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_; ring
  rw [hC]
  simp only [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum]
  rw [show (1 / (4 * (n : ℂ)) * (((n : ℂ) - 2) * ((∑ i, Complex.normSq (u i) : ℝ) : ℂ) +
      ((Complex.normSq (∑ i, u (i, i)) : ℝ) : ℂ))) =
      ((((n - 2) * ∑ x, Complex.normSq (u x) + Complex.normSq (∑ i, u (i, i))) / (4 * n) : ℝ) : ℂ)
    by push_cast; ring, Complex.ofReal_re]

/-- **The norm of `(W⊗W)(Ω)`.** Every unit `u` has `⟨u, (W⊗W)(Ω) u⟩ ≤ (n−1)/(2n)`, with equality
at the maximally entangled vector `ω`, where `Ω = ωω*`; so `N(W⊗W) ≥ (n−1)/(2n)`. -/
theorem wh_tensor_norm (hn : 0 < n) :
    (∀ u : Fin n × Fin n → ℂ, IsUnitVec u →
      (star u ⬝ᵥ (tmap wh wh omega *ᵥ u)).re ≤ (n - 1) / (2 * n)) ∧
    ov (tmap wh wh) (omegaVec (n := n)) omegaVec = (n - 1) / (2 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [quad_wh_tensor, hu]
    have hdiag : Complex.normSq (∑ i, u (i, i)) ≤ n := by
      have h1 := normSq_sum_le (fun _ : Fin n => (1 : ℂ)) (fun i => u (i, i))
      simp only [star_one, one_mul, map_one, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h1
      have h2 : ∑ i, Complex.normSq (u (i, i)) ≤ 1 := by
        rw [← hu, Fintype.sum_prod_type]
        exact sum_le_sum fun i _ => single_le_sum (f := fun j => Complex.normSq (u (i, j)))
          (fun j _ => Complex.normSq_nonneg _) (mem_univ i)
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [ov, omega_eq_vecMulVec hn, quad_wh_tensor, omegaVec_unit hn]
    have hsum : ∑ i : Fin n, omegaVec (i, i) = (n : ℂ) * ((1 / Real.sqrt n : ℝ) : ℂ) := by
      simp [omegaVec]
    have hns : Complex.normSq ((n : ℂ) * ((1 / Real.sqrt n : ℝ) : ℂ)) = n := by
      rw [Complex.normSq_mul, Complex.normSq_natCast, Complex.normSq_ofReal,
        one_div_mul_one_div, Real.mul_self_sqrt hn'.le]
      field_simp
    rw [hsum, hns]
    field_simp
    ring

/-- **"Why composition matters"** (`n = 3`): `⟨ω, (W⊗W)(Ω) ω⟩ = 1/3`, which is the norm of
`(W⊗W)(Ω) = (I/3 + Ω)/4`, while `N(W)² = 1/4`. So `N` is not multiplicative. -/
theorem wh_not_multiplicative :
    IsMaxOverlap (wh (n := 3)) (1 / 2) ∧
    ov (tmap wh wh) (omegaVec (n := 3)) omegaVec = 1 / 3 ∧ (1 / 2 : ℝ) ^ 2 < 1 / 3 := by
  refine ⟨wh_maxOverlap (by norm_num), ?_, by norm_num⟩
  rw [(wh_tensor_norm (n := 3) (by norm_num)).2]
  norm_num

end WernerHolevo

end Papers.LowTotalDegree.AppendixH
