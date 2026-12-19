module

public import Papers.LowTotalDegree.BCSHalting.CVYFullCornerPolar
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Signed corner polar rounding and the precise length loss in the
relator telescope of the CVY coefficient-one proof. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullCornerWord

open Matrix CornerWordTransport CVYFullCornerPolar
open scoped Matrix.Norms.Frobenius

variable {n α : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

def signedUnitary (U : α → unitary M) (a : α × Bool) : unitary M :=
  if a.2 then (U a.1)⁻¹ else U a.1

def signedCorner {P : M} (hP : P.IsHermitian) (B : α → CornerUnitary P)
    (a : α × Bool) : CornerUnitary P :=
  if a.2 then cornerAdj hP (B a.1) else B a.1

theorem exists_signed_polars (U : α → unitary M) (P : M)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    ∃ B : α → CornerUnitary P, ∀ a : α × Bool,
      ‖(signedUnitary U a : M) * P - (signedCorner hP B a).val‖ ^ 2 ≤
        2 * ‖(1 - P) * (U a.1 : M) * P‖ ^ 2 := by
  classical
  choose B hB using fun s => exists_polar_leakage (U s) P hP hPP
  refine ⟨B, ?_⟩
  rintro ⟨s, b⟩
  cases b
  · simpa [signedUnitary, signedCorner] using (hB s).1
  · change ‖(U s : M)ᴴ * P - (B s).valᴴ‖ ^ 2 ≤ _
    exact (hB s).2

private theorem sum_map_nonneg (l : List α) (e : α → ℝ) (he : ∀ a, 0 ≤ e a) :
    0 ≤ (l.map e).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (he a) ih

theorem squared_telescope {P : M} (hP : P.IsHermitian) (hPP : P * P = P)
    (U : α → unitary M) (B : α → CornerUnitary P) (ell : α → ℝ)
    (hEach : ∀ a, ‖(U a : M) * P - (B a).val‖ ^ 2 ≤ 2 * ell a) (r : List α) :
    ‖((r.map U).prod : M) * P - (word hP hPP B r).val‖ ^ 2 ≤
      2 * (r.length : ℝ) * (r.map ell).sum := by
  let e (a : α) := ‖(U a : M) * P - (B a).val‖
  have h := word_right_error hP hPP U B r
  have hSq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).2 h
  have hCS : (r.map e).sum ^ 2 ≤ (r.length : ℝ) * (r.map fun a => e a ^ 2).sum := by
    simpa only [Multiset.sum_coe, Multiset.coe_card, Multiset.map_coe, List.length_map,
      List.map_map, Function.comp_def] using
      Multiset.sq_sum_le_card_mul_sum_sq ((r.map e : List ℝ) : Multiset ℝ)
  have hSum (l : List α) : (l.map fun a => e a ^ 2).sum ≤ 2 * (l.map ell).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hA : e a ^ 2 ≤ 2 * ell a := hEach a
      exact (add_le_add hA ih).trans_eq (by ring)
  exact hSq.trans (hCS.trans ((mul_le_mul_of_nonneg_left (hSum r) (by positivity)).trans_eq
    (by ring)))

/-- The manuscript's pointwise relator estimate, before averaging and using
generator-occurrence domination. -/
theorem relator_error_le {P : M} (hP : P.IsHermitian) (hPP : P * P = P)
    (U : α → unitary M) (B : α → CornerUnitary P) (ell : α → ℝ)
    (hEach : ∀ a, ‖(U a : M) * P - (B a).val‖ ^ 2 ≤ 2 * ell a)
    (r : List α) (L : ℕ) (hr : r.length ≤ L) :
    ‖(word hP hPP B r).val - P‖ ^ 2 ≤
      2 * ‖(((r.map U).prod : M) - 1) * P‖ ^ 2 + 4 * (L : ℝ) * (r.map ell).sum := by
  let X : M := (r.map U).prod
  let Y := (word hP hPP B r).val
  let a := ‖X * P - Y‖
  let b := ‖(X - 1) * P‖
  have hsum : 0 ≤ (r.map ell).sum := sum_map_nonneg r ell fun t => by
    linarith only [hEach t, sq_nonneg ‖(U t : M) * P - (B t).val‖]
  have hlen : (r.length : ℝ) ≤ L := by exact_mod_cast hr
  have ha : a ^ 2 ≤ 2 * (L : ℝ) * (r.map ell).sum :=
    (squared_telescope hP hPP U B ell hEach r).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num)) hsum)
  have hDecomp : Y - P = (Y - X * P) + (X - 1) * P := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  have hNorm : ‖Y - P‖ ≤ a + b := by
    rw [hDecomp]
    simpa only [a, b, norm_sub_rev Y] using norm_add_le (Y - X * P) ((X - 1) * P)
  have hNormSq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 hNorm
  change ‖Y - P‖ ^ 2 ≤ 2 * b ^ 2 + 4 * (L : ℝ) * (r.map ell).sum
  calc
    _ ≤ (a + b) ^ 2 := hNormSq
    _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
    _ ≤ _ := by nlinarith only [ha]

end Papers.LowTotalDegree.BCSHalting.CVYFullCornerWord
