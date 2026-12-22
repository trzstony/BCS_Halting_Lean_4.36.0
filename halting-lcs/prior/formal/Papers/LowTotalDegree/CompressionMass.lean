module

public import Papers.LowTotalDegree.Subspace
import Mathlib.Tactic

/-!
# Mass accounting for orthogonal compression

The two leakage terms of section 4 of the revised label-free note. They describe the exact
Hilbert–Schmidt mass lost when a matrix is compressed on both sides.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Hilbert–Schmidt Pythagoras for the two complementary left compressions. -/
lemma hs_left_split {P : Matrix n n ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    (W : Matrix n n ℂ) : hs (P * W) + hs ((1 - P) * W) = hs W := by
  have hQ : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hP.eq]
  have hQsq : (1 - P) * (1 - P) = 1 - P := by
    noncomm_ring [hp]
  rw [hs_eq_trace_re, hs_eq_trace_re, hs_eq_trace_re, conjTranspose_mul, conjTranspose_mul,
    hP.eq, hQ, Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc P P,
    Matrix.mul_assoc Wᴴ (1 - P), ← Matrix.mul_assoc (1 - P) (1 - P), hp, hQsq,
    ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.add_mul]
  simp

/-- Hilbert–Schmidt Pythagoras for the two complementary right compressions. -/
lemma hs_right_split {P : Matrix n n ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    (W : Matrix n n ℂ) : hs (W * P) + hs (W * (1 - P)) = hs W := by
  have h₁ : hs (W * P) = hs (P * Wᴴ) := by
    rw [← hs_conjTranspose (W * P), conjTranspose_mul, hP.eq]
  have h₂ : hs (W * (1 - P)) = hs ((1 - P) * Wᴴ) := by
    rw [← hs_conjTranspose (W * (1 - P)), conjTranspose_mul, conjTranspose_sub,
      conjTranspose_one, hP.eq]
  rw [h₁, h₂, hs_left_split hP hp, hs_conjTranspose]

/-- Both left and right leakage together account for all mass lost by compression. -/
theorem hs_compression_loss {P : Matrix n n ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    (W : Matrix n n ℂ) :
    hs W - hs (P * W * P) = hs ((1 - P) * W) + hs (P * W * (1 - P)) := by
  linarith only [hs_left_split hP hp W, hs_right_split hP hp (P * W)]

/-- Exact mass identity for the complete check, split into its energy term and the two
leakage terms. The estimates of the last two sums by the cut energy are separate. -/
theorem Setup.lhs_compressed_CW_exact {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty n]
    (S : Setup n ι) {P : Matrix n n ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    (W : κ → Matrix n n ℂ) :
    lhs W - lhs (fun a => P * S.CW W a * P) =
      Fintype.card n * S.energy W + (∑ a, hs ((1 - P) * S.CW W a)) +
        ∑ a, hs (P * S.CW W a * (1 - P)) := by
  classical
  have h :
      lhs (S.CW W) - lhs (fun a => P * S.CW W a * P) =
        (∑ a, hs ((1 - P) * S.CW W a)) + ∑ a, hs (P * S.CW W a * (1 - P)) := by
    unfold lhs
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun a _ => hs_compression_loss hP hp (S.CW W a)
  rw [S.lhs_CW] at h
  linarith only [h]

end Papers.LowTotalDegree.Joint
