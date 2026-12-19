module

public import Papers.LowTotalDegree.BCSHalting.CVYFullCharacterConditioning
public import Papers.LowTotalDegree.BCSHalting.ALTSpectralRankTrace
import Mathlib.Tactic

/-! The CVY complementary representation is a direct sum of deterministic
trace-character selections in one anchor eigenbasis. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullComplementScore

open Matrix Finset BaseSchmidtMismatch ALTHermitianCoarea ALTTraceCoverage
open ALTSpectralRankTrace TraceCharacter CVYFullCharacterConditioning

variable {n F S : Type} [Fintype n] [DecidableEq n] [Field F] [Algebra (ZMod 2) F]
variable [Finite F] [CharP F 2] [Fintype S]
local notation "M" => Matrix n n ℂ

def diagonalCharacter (χ : n → F) (a : F) : M := weight (fun i => sign (χ i) a)

omit [Fintype n] [Finite F] [CharP F 2] in
theorem diagonalCharacter_zero (χ : n → F) : diagonalCharacter χ 0 = (1 : M) := by
  simp [diagonalCharacter, weight, sign, bitSign]

omit [Finite F] [CharP F 2] in
theorem diagonalCharacter_add (χ : n → F) (a b : F) :
    diagonalCharacter χ (a + b) = diagonalCharacter χ a * diagonalCharacter χ b := by
  simp only [diagonalCharacter, sign_add, weight_mul]

omit [Finite F] [CharP F 2] in
theorem diagonalCharacter_unitary (χ : n → F) (a : F) : diagonalCharacter χ a ∈ unitary M := by
  have hH : star (diagonalCharacter χ a) = diagonalCharacter χ a := weight_hermitian _
  have hS : diagonalCharacter χ a * diagonalCharacter χ a = 1 := by
    rw [diagonalCharacter, weight_mul]
    have hh (i : n) : sign (χ i) a * sign (χ i) a = 1 := by
      rcases sign_cases (χ i) a with ha | ha <;> simp [ha]
    simp [hh, weight]
  exact ⟨by rw [hH, hS], by rw [hH, hS]⟩

def diagonalRepresentation (χ : n → F) : Multiplicative F →* unitary M where
  toFun a := ⟨diagonalCharacter χ a.toAdd, diagonalCharacter_unitary χ a.toAdd⟩
  map_one' := Subtype.ext (diagonalCharacter_zero χ)
  map_mul' a b := Subtype.ext (diagonalCharacter_add χ a.toAdd b.toAdd)

def basisRepresentation (u : unitary M) (χ : n → F) : Multiplicative F →* unitary M where
  toFun a := ⟨basis u (diagonalRepresentation χ a : M),
    Unitary.map_mem (basis u) (diagonalRepresentation χ a).property⟩
  map_one' := by
    apply Subtype.ext
    change basis u (diagonalRepresentation χ 1 : M) = 1
    rw [map_one, Submonoid.coe_one, map_one]
  map_mul' a b := by
    apply Subtype.ext
    change basis u (diagonalRepresentation χ (a * b) : M) =
      basis u (diagonalRepresentation χ a : M) * basis u (diagonalRepresentation χ b : M)
    rw [(diagonalRepresentation χ).map_mul]
    exact map_mul (basis u) _ _

omit [Finite F] [CharP F 2] in
theorem evaluation_trace (u : unitary M) (χ : n → F) (X : M) (a : F) :
    (X * (basisRepresentation u χ (Multiplicative.ofAdd a) : M)).trace.re =
      ∑ i, ((basis u).symm X i i).re * sign (χ i) a := by
  let T := basis u
  let Y := T.symm X
  change (X * T (diagonalCharacter χ a)).trace.re = _
  have hY : T Y = X := T.apply_symm_apply X
  calc
    _ = (T Y * T (diagonalCharacter χ a)).trace.re :=
      congrArg (fun Z : M => (Z * T (diagonalCharacter χ a)).trace.re) hY.symm
    _ = (T (Y * diagonalCharacter χ a)).trace.re := by rw [map_mul]
    _ = (Y * diagonalCharacter χ a).trace.re := traceR_basis u _
    _ = _ := by
      simp only [Y, T, diagonalCharacter, weight, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

def totalScore (gen : S ↪ F) (H : S → M) (π : Multiplicative F →* unitary M) : ℝ :=
  ∑ s, (H s * (π (Multiplicative.ofAdd (gen s)) : M)).trace.re

set_option maxHeartbeats 650000 in
-- Match the anchor eigenvalues and commute the generator/eigenvector finite sums.
theorem exists_anchor_score (gen : S ↪ F) (hgen : ∀ s, gen s ≠ 0)
    (H : S → M) (hH : ∀ s, (H s).IsHermitian) (s₀ : S) :
    ∃ π : Multiplicative F →* unitary M,
      (∑ i, |(hH s₀).eigenvalues i|) ≤ totalScore gen H π := by
  classical
  let u := (hH s₀).eigenvectorUnitary
  let T := basis u
  let d (i : n) (s : S) := (T.symm (H s) i i).re
  have hEigen : (fun i => d i s₀) = (hH s₀).eigenvalues := by
    funext i
    have hS : T (weight (hH s₀).eigenvalues) = H s₀ := (hH s₀).spectral_theorem.symm
    have h := congrArg T.symm hS
    rw [T.symm_apply_apply] at h
    change (T.symm (H s₀) i i).re = _
    rw [← h, weight, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  choose χ hχ using fun i : n => exists_character_score gen hgen s₀ (d i)
  refine ⟨basisRepresentation u χ, ?_⟩
  simp only [totalScore, evaluation_trace]
  rw [Finset.sum_comm, ← hEigen]
  refine Finset.sum_le_sum fun i _ => (hχ i).trans_eq ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have hh : sign (gen s) (χ i) = sign (χ i) (gen s) := by
    unfold sign
    rw [mul_comm]
  rw [hh]

theorem exists_average_score [Nonempty S] (gen : S ↪ F) (hgen : ∀ s, gen s ≠ 0)
    (H : S → M) (hH : ∀ s, (H s).IsHermitian) :
    ∃ π : Multiplicative F →* unitary M,
      (∑ s, ∑ i, |(hH s).eigenvalues i|) / Fintype.card S ≤ totalScore gen H π := by
  classical
  let f (s : S) := ∑ i, |(hH s).eigenvalues i|
  obtain ⟨s, -, hMax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨π, hπ⟩ := exists_anchor_score gen hgen H hH s
  refine ⟨π, le_trans ?_ hπ⟩
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card S : ℝ))).mpr
  have hSum : (∑ t, f t) ≤ ∑ _ : S, f s :=
    Finset.sum_le_sum fun t _ => hMax t (Finset.mem_univ t)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hSum

end Papers.LowTotalDegree.BCSHalting.CVYFullComplementScore
