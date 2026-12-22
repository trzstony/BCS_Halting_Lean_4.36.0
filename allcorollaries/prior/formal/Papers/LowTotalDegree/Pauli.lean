module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The Pauli example ("Why the list condition matters")

Source: revised `label-free-final.tex`, Section 1, paragraph "Why the list condition matters".

## Main results

* `bloch_bound` — for Hermitian `X, Z` with `X² = Z² = I`, `XZ = −ZX`, and any density matrix
  `ρ`, `(Re tr ρX)² + (Re tr ρZ)² ≤ 1`.
* `abs_add_abs_le` — consequently `|tr ρX| + |tr ρZ| ≤ √2`, the bound behind the correlation cap
  `1/√2`.
* `commutator_normSq_of_anticomm` — anticommuting Hermitian involutions have
  `tr([P,Q]ᴴ[P,Q]) = 4 tr I`, i.e. normalized squared commutator `4`.
* `spectralL_eigen` — if `U(W) = E_i B_i W B_i` acts on `W` by signs, with exactly `k` of `2s`
  observables anticommuting with `W`, then `L W = (k/(2s)) W`.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Matrix Real
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `tr(ρ Aᴴ A)` has nonnegative real part for positive semidefinite `ρ`. -/
lemma re_trace_mul_conjTranspose_mul_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (A : Matrix n n ℂ) : 0 ≤ (ρ * (Aᴴ * A)).trace.re := by
  have h : (A * ρ * Aᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same A
  have ht : (ρ * (Aᴴ * A)).trace = (A * ρ * Aᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [ht]
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

/-- If `N` is Hermitian with `N² = I`, then `Re tr(ρN) ≤ Re tr ρ` for positive semidefinite
`ρ` (`I − N = (I − N)ᴴ(I − N)/2`). -/
lemma re_trace_mul_le_of_sq_eq_one {ρ N : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hN : Nᴴ = N)
    (hN2 : N * N = 1) : (ρ * N).trace.re ≤ ρ.trace.re := by
  have hsq : (1 - N)ᴴ * (1 - N) = (2 : ℂ) • (1 - N) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hN]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hN2]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [two_smul]; abel
  have h := re_trace_mul_conjTranspose_mul_nonneg hρ (1 - N)
  rw [hsq, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.trace_sub] at h
  simp only [smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.sub_im] at h
  norm_num at h
  linarith

/-- **Bloch bound.** For Hermitian `X, Z` with `X² = Z² = I`, `XZ = −ZX` and a density matrix
`ρ`, `(Re tr ρX)² + (Re tr ρZ)² ≤ 1`. -/
theorem bloch_bound {ρ X Z : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hX : Xᴴ = X) (hZ : Zᴴ = Z) (hX2 : X * X = 1) (hZ2 : Z * Z = 1)
    (hXZ : X * Z = -(Z * X)) :
    (ρ * X).trace.re ^ 2 + (ρ * Z).trace.re ^ 2 ≤ 1 := by
  set x := (ρ * X).trace.re
  set z := (ρ * Z).trace.re
  set s := x ^ 2 + z ^ 2 with hs
  by_contra hcon
  push Not at hcon
  have hs0 : 0 < s := by linarith
  set c : ℝ := 1 / √s
  have hc : c ^ 2 * s = 1 := by
    simp only [c]; rw [div_pow, sq_sqrt hs0.le]; field_simp
  -- `N = c (x X + z Z)` satisfies `N² = I`
  set N : Matrix n n ℂ := ((c * x : ℝ) : ℂ) • X + ((c * z : ℝ) : ℂ) • Z
  have hNh : Nᴴ = N := by
    simp [N, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hZ]
  have hN2 : N * N = 1 := by
    simp only [N, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hX2, hZ2,
      hXZ, smul_neg]
    have : ((c * x : ℝ) : ℂ) * ((c * x : ℝ) : ℂ) + ((c * z : ℝ) : ℂ) * ((c * z : ℝ) : ℂ) = 1 := by
      have : (c * x) * (c * x) + (c * z) * (c * z) = 1 := by rw [← hc, hs]; ring
      exact_mod_cast this
    calc _ = (((c * x : ℝ) : ℂ) * ((c * x : ℝ) : ℂ) + ((c * z : ℝ) : ℂ) * ((c * z : ℝ) : ℂ)) •
          (1 : Matrix n n ℂ) := by module
      _ = 1 := by rw [this, one_smul]
  have hle := re_trace_mul_le_of_sq_eq_one hρ hNh hN2
  have hval : (ρ * N).trace.re = c * s := by
    simp only [N, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    simp only [x, z, hs]; ring
  rw [hval, htr, Complex.one_re] at hle
  -- `c s = √s ≤ 1` forces `s ≤ 1`
  have : c * s = √s := by
    simp only [c]; field_simp; rw [sq_sqrt hs0.le]
  rw [this] at hle
  have : s ≤ 1 := by
    have := (sqrt_le_one (x := s)).mp hle; exact this
  linarith

/-- **Correlation cap.** If `a² + b² ≤ 1` then `|a| + |b| ≤ √2`; averaged over the pair
`X_j, Z_j` this caps the correlation at `1/√2`. -/
theorem abs_add_abs_le {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) : |a| + |b| ≤ √2 := by
  rw [le_sqrt (by positivity) (by norm_num)]
  have := sq_abs a; have := sq_abs b
  nlinarith [sq_nonneg (|a| - |b|)]

/-- **Anticommuting involutions have squared commutator `4`.** If `P, Q` are Hermitian with
`P² = Q² = I` and `PQ = −QP`, then `tr([P,Q]ᴴ[P,Q]) = 4 tr I`. -/
theorem commutator_normSq_of_anticomm {P Q : Matrix n n ℂ} (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hP2 : P * P = 1) (hQ2 : Q * Q = 1) (hPQ : P * Q = -(Q * P)) :
    ((P * Q - Q * P)ᴴ * (P * Q - Q * P)).trace = 4 * (1 : Matrix n n ℂ).trace := by
  have hc : P * Q - Q * P = (2 : ℂ) • (P * Q) := by
    rw [hPQ, two_smul]; abel
  rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP, hQ]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
  have : Q * P * (P * Q) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P P Q, hP2, Matrix.one_mul, hQ2]
  rw [this]
  simp; norm_num

omit [DecidableEq n] in
/-- Commuting matrices have zero commutator. -/
theorem commutator_eq_zero_of_comm {P Q : Matrix n n ℂ} (h : P * Q = Q * P) :
    P * Q - Q * P = 0 := sub_eq_zero.mpr h

omit [DecidableEq n] in
/-- **The spectral operator on a sign eigenvector.** Let `B : ι → M` with `|ι| = 2s > 0` and
`B_i W B_i = σ_i W` with `σ_i = −1` for exactly `k` indices and `+1` otherwise. Then
`U W = (1 − k/s) W` and `L W = (I − U)W/2 = (k/(2s)) W`. -/
theorem spectralL_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] {s k : ℕ}
    (hcard : Fintype.card ι = 2 * s) (hs : 0 < s) (B : ι → Matrix n n ℂ) (W : Matrix n n ℂ)
    (K : Finset ι) (hK : K.card = k)
    (hsign : ∀ i, B i * W * B i = if i ∈ K then -W else W) :
    let U := (1 / (2 * s : ℂ)) • ∑ i, B i * W * B i
    (1 / 2 : ℂ) • (W - U) = ((k : ℂ) / (2 * s)) • W := by
  intro U
  have hsum : ∑ i, B i * W * B i = ((2 * s : ℕ) - 2 * k : ℂ) • W := by
    simp_rw [hsign]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hK]
    have hcomp : (Finset.univ.filter fun i => i ∉ K).card = 2 * s - k := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Finset.card_univ, hcard, Finset.filter_mem_eq_inter, Finset.univ_inter, hK]
    rw [hcomp]
    have hk : k ≤ 2 * s := by
      rw [← hK, ← hcard]; exact Finset.card_le_univ K
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_sub hk]
    push_cast
    module
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [U, hsum, smul_smul]
  rw [show W - ((1 / (2 * s : ℂ)) * (((2 * s : ℕ) : ℂ) - 2 * k)) • W =
      (1 - (1 / (2 * s : ℂ)) * (((2 * s : ℕ) : ℂ) - 2 * k)) • W by rw [sub_smul, one_smul],
    smul_smul]
  congr 1
  push_cast
  field_simp
  ring

end Papers.LowTotalDegree
