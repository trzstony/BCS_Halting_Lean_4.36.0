module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# The finite examples of Appendix A

Source: revised `label-free-final.tex`, Appendix A.2 ("A map outside the square case" and
"Symmetry in Lemma 2.2").

## Main results

* **Asymmetric cycle** (`cycle_p_eq`, `cycle_middle_fraction_lt`): on `ℝ⁴` with atoms `e_j` and
  `Ψ(e_j)(X) = X_{j+1,j+1} E_{jj}` (indices mod 4), the functional
  `p(a ⊗ b ⊗ c) = t(M(a) Ψ(b)(M(c)))` is uniform on the triples `(j, j, j+1)`, and with
  `D = diag(100^j)` one gets `p(D₂/H) < (3/102 + 1/2)/4 < 1/6`. Also `Ψ(1)` is unital and
  trace preserving (`cycle_unital`, `cycle_trace_preserving`) and each `Ψ(e_j)` has the single
  Kraus operator `E_{j,j+1}` (`cycle_kraus`), so the symmetry hypothesis cannot be dropped.
* **A map outside the square case** (`offDiag_eq_kraus`, `offDiag_le_omega`,
  `offDiag_not_square`, `offDiag_mass`): for `n ≥ 2`, `T = Ω − Δ/n` has Kraus operators
  `E_{ij}/√n` (`i ≠ j`), is dominated by `Ω` on positive matrices, has `Ω T Ω = (1 − 1/n) Ω`, and
  is not the composition square of any Hilbert–Schmidt self-adjoint linear map. Mass
  `1 − 1/n ≥ 11/12` holds for `n ≥ 12`.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Matrix Finset
open scoped ComplexOrder

/-! ### The asymmetric four-cycle -/

/-- The successor on `Fin 4`. -/
def succ4 (j : Fin 4) : Fin 4 := j + 1

/-- `Ψ(e_j)(X) = X_{j+1,j+1} E_{jj}`. -/
noncomputable def cyclePsi (j : Fin 4) (X : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  X (succ4 j) (succ4 j) • Matrix.single j j 1

/-- Normalized trace on `4 × 4` matrices. -/
noncomputable def ntr4 (X : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := X.trace / 4

/-- `M(e_a) = Ψ(e_a)(I) = E_{aa}`. -/
lemma cyclePsi_one (a : Fin 4) : cyclePsi a 1 = Matrix.single a a 1 := by
  simp [cyclePsi]

/-- The weight `p(e_a ⊗ e_b ⊗ e_c) = t(M(e_a) Ψ(e_b)(M(e_c)))`. -/
noncomputable def cycleP (a b c : Fin 4) : ℝ :=
  ntr4 (cyclePsi a 1 * cyclePsi b (cyclePsi c 1))

/-- `p` is uniform on the triples `(j, j, j + 1)`. -/
theorem cycle_p_eq (a b c : Fin 4) :
    cycleP a b c = if a = b ∧ c = succ4 b then 1 / 4 else 0 := by
  unfold cycleP ntr4
  simp only [cyclePsi_one]
  unfold cyclePsi
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [succ4, Matrix.trace, Fin.sum_univ_four, Matrix.single, Matrix.mul_apply]

/-- The spectral values `d_j = 100^j`. -/
def cycleD (j : Fin 4) : ℝ := 100 ^ (j : ℕ)

/-- **Symmetry is needed in Lemma 2.2.** `p(D₂/H) = ∑ p_{abc} d_b/(d_a + d_b + d_c) < 1/6`. -/
theorem cycle_middle_fraction_lt :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      cycleP a b c * (cycleD b / (cycleD a + cycleD b + cycleD c)) < 1 / 6 := by
  simp only [cycle_p_eq]
  simp [Fin.sum_univ_four, succ4, cycleD]
  norm_num

/-- The bound used in the source: `(3/102 + 1/2)/4 < 1/6`. -/
theorem cycle_source_bound : ((3 : ℝ) / 102 + 1 / 2) / 4 < 1 / 6 := by norm_num

/-- `Ψ(1)(I) = I`. -/
theorem cycle_unital : ∑ j : Fin 4, cyclePsi j 1 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [cyclePsi, Matrix.single]

/-- `Ψ(1)` is trace preserving (`Ψ(1)^*(I) = I`). -/
theorem cycle_trace_preserving (X : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ j : Fin 4, cyclePsi j X).trace = X.trace := by
  simp [cyclePsi, Matrix.trace, Fin.sum_univ_four, Matrix.single, succ4]
  ring

/-- Each `Ψ(e_j)` is CP with the single Kraus operator `E_{j,j+1}`. -/
theorem cycle_kraus (j : Fin 4) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    cyclePsi j X = Matrix.single j (succ4 j) 1 * X * (Matrix.single j (succ4 j) 1)ᵀ := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [cyclePsi, succ4, Matrix.single, Matrix.mul_apply, Function.swap]

/-- `Ψ(e_0)` is not self-adjoint: `t(E₀₀ Ψ(e₀)(E₁₁)) ≠ t(Ψ(e₀)(E₀₀) E₁₁)`. -/
theorem cycle_not_selfAdjoint :
    ntr4 (Matrix.single 0 0 1 * cyclePsi 0 (Matrix.single 1 1 1)) ≠
      ntr4 (cyclePsi 0 (Matrix.single 0 0 1) * Matrix.single 1 1 1) := by
  simp [ntr4, cyclePsi, succ4, Matrix.trace, Fin.sum_univ_four, Matrix.single,
    Matrix.mul_apply]

/-! ### A map outside the square case -/

variable {n : ℕ}

/-- `T = Ω − Δ/n`, written entrywise: `T(X) = diag((tr X − X_{ii})/n)`. -/
noncomputable def offDiagT (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => (X.trace - X i i) / n

/-- `T = Ω − Δ/n`: `T(X) = t(X) I − diag(X)/n` with `t = tr/n`. -/
theorem offDiag_eq_omega_sub (X : Matrix (Fin n) (Fin n) ℂ) :
    offDiagT X = (X.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (1 / (n : ℂ)) • Matrix.diagonal X.diag := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [offDiagT]; ring
  · simp [offDiagT, hab]

/-- `T` has Kraus operators `E_{ij}/√n` for `i ≠ j`:
`T(X) = (1/n) ∑_{i ≠ j} E_{ij} X E_{ji}`. -/
theorem offDiag_eq_kraus (X : Matrix (Fin n) (Fin n) ℂ) :
    offDiagT X = (1 / (n : ℂ)) • ∑ i : Fin n, ∑ j ∈ univ.erase i,
      Matrix.single i j 1 * X * Matrix.single j i 1 := by
  have hterm : ∀ i j : Fin n, Matrix.single i j (1 : ℂ) * X * Matrix.single j i 1 =
      Matrix.single i i (X j j) := by
    intro i j; rw [Matrix.single_mul_mul_single]; simp
  simp_rw [hterm]
  ext a b
  simp only [offDiagT, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.single_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp only [and_self, ite_true]
      rw [Matrix.trace, ← Finset.add_sum_erase _ _ (mem_univ a)]
      simp only [Matrix.diag_apply]
      ring
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ => by
        rw [ite_eq_right_iff]; intro h; exact absurd h.1.symm hia.symm
    · simp
  · have hne : ∀ c : Fin n, ¬ (c = a ∧ c = b) := fun c h => hab (h.1.symm.trans h.2)
    simp [hab, hne]

/-- Hilbert–Schmidt inner product `⟨X, Y⟩ = tr(Xᴴ Y)`. -/
noncomputable def hsInner (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ := (Xᴴ * Y).trace

/-- A traceless diagonal matrix is an eigenvector of `T` with eigenvalue `−1/n`. -/
theorem offDiag_traceless_diag (d : Fin n → ℂ) (hd : ∑ i, d i = 0) :
    offDiagT (Matrix.diagonal d) = (-(1 / (n : ℂ))) • Matrix.diagonal d := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [offDiagT, Matrix.trace_diagonal, hd]; ring
  · simp [offDiagT, hab]

lemma hsInner_self_re_nonneg (Y : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ (hsInner Y Y).re := by
  simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  have : star (Y j i) * Y j i = ((Complex.normSq (Y j i) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [this, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- **`T` is not a composition square of a self-adjoint map** (`n ≥ 2`). If `S` is linear and
self-adjoint for the Hilbert–Schmidt inner product, then `S ∘ S ≠ T`. -/
theorem offDiag_not_square (hn : 2 ≤ n)
    (S : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hS : ∀ X Y, hsInner (S X) Y = hsInner X (S Y)) :
    ¬ ∀ X, S (S X) = offDiagT X := by
  intro hT
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let d : Fin n → ℂ := Pi.single a 1 - Pi.single b 1
  have hd : ∑ i, d i = 0 := by
    simp [d, Finset.sum_sub_distrib]
  set D := Matrix.diagonal d
  have hval : hsInner D (S (S D)) = hsInner (S D) (S D) := (hS D (S D)).symm
  rw [hT, offDiag_traceless_diag d hd] at hval
  have hsum : hsInner D D = ((∑ i, Complex.normSq (d i) : ℝ) : ℂ) := by
    simp only [hsInner, D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have hpos : 0 < ∑ i, Complex.normSq (d i) := by
    have hda : d a = 1 := by simp [d, hab]
    calc (0 : ℝ) < Complex.normSq (d a) := by rw [hda]; simp
      _ ≤ ∑ i, Complex.normSq (d i) :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (mem_univ a)
  have hleft : hsInner D ((-(1 / (n : ℂ))) • D) =
      ((-(1 / (n : ℝ)) * ∑ i, Complex.normSq (d i) : ℝ) : ℂ) := by
    rw [show hsInner D ((-(1 / (n : ℂ))) • D) = (-(1 / (n : ℂ))) * hsInner D D by
      simp [hsInner, Matrix.trace_smul], hsum]
    push_cast; ring
  rw [hleft] at hval
  have hre := congrArg Complex.re hval
  rw [Complex.ofReal_re] at hre
  have hright := hsInner_self_re_nonneg (S D)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : 0 < 1 / (n : ℝ) * ∑ i, Complex.normSq (d i) := by positivity
  linarith

/-- `T(I) = (1 − 1/n) I`, so `Ω T Ω = (1 − 1/n) Ω` and `m(Y) = 1 − 1/n`. -/
theorem offDiag_one (hn : 1 ≤ n) :
    offDiagT (1 : Matrix (Fin n) (Fin n) ℂ) = (1 - 1 / (n : ℂ)) • 1 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  ext a b
  by_cases hab : a = b
  · subst hab; simp [offDiagT, Matrix.trace_one]; field_simp
  · simp [offDiagT, hab]

/-- `Ω − T = Δ/n` is positive: `T(X) ⪯ Ω(X)` for positive semidefinite `X`. -/
theorem offDiag_le_omega {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) :
    ((X.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ) - offDiagT X).PosSemidef := by
  have : (X.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ) - offDiagT X =
      (1 / (n : ℂ)) • Matrix.diagonal X.diag := by
    rw [offDiag_eq_omega_sub]; abel
  rw [this]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Matrix.PosSemidef.zero
  have hpos : Matrix.PosSemidef (Matrix.diagonal X.diag) := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact hX.diag_nonneg
  have hc : (0 : ℂ) ≤ 1 / (n : ℂ) := by
    rw [show (1 / (n : ℂ)) = ((1 / (n : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / n)
  exact hpos.smul hc

/-- Mass `1 − 1/n ≥ 11/12` exactly when `n ≥ 12`. -/
theorem offDiag_mass (hn : 12 ≤ n) : (11 : ℝ) / 12 ≤ 1 - 1 / (n : ℝ) := by
  have : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 1 / (n : ℝ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) this
  linarith

end Papers.LowTotalDegree
