module

public import Papers.LowTotalDegree.BCSHalting.CVYFullPolarScore
public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAmbientSlice
import Mathlib.Tactic

/-! Joining the retained and complementary representations in the literal
orthogonal corners of the input matrix space, including zero-rank corners. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullRepresentationJoin

open Matrix Finset Round ALTCornerGapFrame CVYFullPolarScore CVYFullHermitianDefects
open CVYFullSpectralAmbientSlice
open scoped Matrix.Norms.Frobenius

variable {n F S : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
local notation "C" r => Matrix (Fin r) (Fin r) ℂ
local notation "D" => (Fintype.card n : ℝ)

omit [Fintype n] [DecidableEq n] in
theorem lift_one {r : ℕ} (J : Matrix n (Fin r) ℂ) : lift J (1 : C r) = J * Jᴴ := by
  rw [lift, Matrix.mul_one]

omit [DecidableEq n] in
theorem lift_support {r : ℕ} (J : Matrix n (Fin r) ℂ) (hJ : Jᴴ * J = 1)
    (P : M) (hP : J * Jᴴ = P) (X : C r) : P * lift J X = lift J X ∧ lift J X * P = lift J X := by
  rw [← hP, ← lift_one, ← lift_mul J hJ, ← lift_mul J hJ, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, rfl⟩

omit [DecidableEq n] in
theorem cross_zero {r t : ℕ} (J : Matrix n (Fin r) ℂ) (K : Matrix n (Fin t) ℂ)
    (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (P Q : M) (hP : J * Jᴴ = P) (hQ : K * Kᴴ = Q)
    (hPQ : P * Q = 0) (X : C r) (Y : C t) : lift J X * lift K Y = 0 := by
  calc
    _ = (lift J X * P) * (Q * lift K Y) := by
      rw [(lift_support J hJ P hP X).2, (lift_support K hK Q hQ Y).1]
    _ = lift J X * (P * Q) * lift K Y := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hPQ, Matrix.mul_zero, Matrix.zero_mul]

variable [Ring F]

set_option maxHeartbeats 700000 in
-- Check both block products after killing the original-space off-diagonal terms.
def join {r t : ℕ} (P : M) (hP : IsProj P)
    (J : Matrix n (Fin r) ℂ) (K : Matrix n (Fin t) ℂ)
    (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (hJP : J * Jᴴ = P) (hKQ : K * Kᴴ = 1 - P)
    (πP : Multiplicative F →* unitary (C r)) (πQ : Multiplicative F →* unitary (C t)) :
    Multiplicative F →* unitary M := by
  let Q : M := 1 - P
  have hj1 : lift J (1 : C r) = P := (lift_one J).trans hJP
  have hk1 : lift K (1 : C t) = Q := (lift_one K).trans hKQ
  have hPQ : P * Q = 0 := by simp only [Q, Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self]
  have hQP : Q * P = 0 := by simp only [Q, Matrix.sub_mul, Matrix.one_mul, hP.2, sub_self]
  have hSum : P + Q = 1 := by simp only [Q, add_sub_cancel]
  let A (x : Multiplicative F) := lift J (πP x : C r) + lift K (πQ x : C t)
  have hA (x : Multiplicative F) : A x ∈ unitary M := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (lift J (πP x : C r) + lift K (πQ x : C t))ᴴ *
      (lift J (πP x : C r) + lift K (πQ x : C t)) = 1
    simp only [Matrix.conjTranspose_add, lift_adjoint, Matrix.add_mul, Matrix.mul_add]
    rw [cross_zero J K hJ hK P Q hJP hKQ hPQ, cross_zero K J hK hJ Q P hKQ hJP hQP,
      ← lift_mul J hJ, ← lift_mul K hK]
    have h1 : (πP x : C r)ᴴ * (πP x : C r) = 1 := Unitary.star_mul_self_of_mem (πP x).property
    have h2 : (πQ x : C t)ᴴ * (πQ x : C t) = 1 := Unitary.star_mul_self_of_mem (πQ x).property
    rw [h1, h2, hj1, hk1, add_zero, zero_add, hSum]
  refine { toFun := fun x => ⟨A x, hA x⟩, map_one' := ?_, map_mul' := ?_ }
  · apply Subtype.ext
    change lift J (πP 1 : C r) + lift K (πQ 1 : C t) = (1 : M)
    rw [map_one, map_one, Submonoid.coe_one, Submonoid.coe_one, hj1, hk1, hSum]
  · intro x y
    apply Subtype.ext
    change lift J (πP (x * y) : C r) + lift K (πQ (x * y) : C t) = A x * A y
    simp only [map_mul, Submonoid.coe_mul, lift_mul J hJ, lift_mul K hK, A,
      Matrix.add_mul, Matrix.mul_add]
    rw [cross_zero J K hJ hK P Q hJP hKQ hPQ, cross_zero K J hK hJ Q P hKQ hJP hQP,
      add_zero, zero_add]

theorem join_apply {r t : ℕ} (P : M) (hP : IsProj P)
    (J : Matrix n (Fin r) ℂ) (K : Matrix n (Fin t) ℂ)
    (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (hJP : J * Jᴴ = P) (hKQ : K * Kᴴ = 1 - P)
    (πP : Multiplicative F →* unitary (C r)) (πQ : Multiplicative F →* unitary (C t))
    (x : Multiplicative F) :
    (join P hP J K hJ hK hJP hKQ πP πQ x : M) = lift J (πP x : C r) + lift K (πQ x : C t) := rfl

variable [Fintype S]

def score (gen : S → F) (U : S → unitary M) (π : Multiplicative F →* unitary M) : ℝ :=
  (∑ s, tau (hermPart (U s) * (π (Multiplicative.ofAdd (gen s)) : M))) / (Fintype.card S : ℝ)

theorem score_join {r t : ℕ} (gen : S → F) (U : S → unitary M) (P : M) (hP : IsProj P)
    (J : Matrix n (Fin r) ℂ) (K : Matrix n (Fin t) ℂ)
    (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (hJP : J * Jᴴ = P) (hKQ : K * Kᴴ = 1 - P)
    (πP : Multiplicative F →* unitary (C r)) (πQ : Multiplicative F →* unitary (C t)) :
    score gen U (join P hP J K hJ hK hJP hKQ πP πQ) =
      (∑ s, tau (hermPart (U s) * lift J (πP (Multiplicative.ofAdd (gen s))))) /
        (Fintype.card S : ℝ) +
      (∑ s, tau (hermPart (U s) * lift K (πQ (Multiplicative.ofAdd (gen s))))) /
        (Fintype.card S : ℝ) := by
  simp only [score, join_apply, Matrix.mul_add, tau, Matrix.trace_add, Complex.add_re, add_div,
    Finset.sum_add_distrib]

variable [CharP F 2]

theorem score_distance [Nonempty n] [Nonempty S] (gen : S → F) (U : S → unitary M)
    (π : Multiplicative F →* unitary M) :
    (∑ s, normSq ((U s : M) - (π (Multiplicative.ofAdd (gen s)) : M))) / (Fintype.card S : ℝ) =
      2 * (1 - score gen U π) := by
  let c (s : S) := (hermPart (U s) * (π (Multiplicative.ofAdd (gen s)) : M)).trace.re
  have hEach (s : S) : ‖(U s : M) - (π (Multiplicative.ofAdd (gen s)) : M)‖ ^ 2 =
      2 * (D - c s) := by
    have h := representation_reflection π (gen s)
    have hP : IsProj (1 : M) := ⟨Matrix.isHermitian_one, Matrix.mul_one _⟩
    simpa only [Matrix.mul_one, Matrix.trace_one, Complex.natCast_re, c] using
      compression_score_gap (U s) 1 (π (Multiplicative.ofAdd (gen s))) hP h.1 h.2 (Matrix.one_mul _)
  simp only [normSq, hEach, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, score, tau, c]
  have hD : D ≠ 0 := by positivity
  have hm : (Fintype.card S : ℝ) ≠ 0 := by positivity
  field_simp

end Papers.LowTotalDegree.BCSHalting.CVYFullRepresentationJoin
