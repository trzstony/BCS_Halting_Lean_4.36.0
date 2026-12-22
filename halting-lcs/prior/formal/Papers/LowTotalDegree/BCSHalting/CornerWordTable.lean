module
public import Papers.LowTotalDegree.BCSHalting.BlockPolarDefect
public import Papers.LowTotalDegree.BCSHalting.CornerTraceScaling
import Mathlib.Tactic

/-! One common blockwise error envelope for every short tested word
equality. Its total ambient energy pays once for each original equality
and once for the worst polar replacement, rather than a product of
the number of words and the number of blocks. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CornerWordTable
open Matrix Finset SlofstraSixRows CornerWordTransport BlockDiagonalEnergy
open UniformWordProjections
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder
variable {n Y A R : Type} [Fintype n] [DecidableEq n] [Fintype Y] [Fintype R]
local notation "M" => Matrix n n ℂ

theorem projected_energy {q : Y → M} (hq : Partition q) (X : M) :
    (∑ y, ‖X * q y‖ ^ 2) = ‖X‖ ^ 2 := by
  rw [← energy_sum hq (fun y => X * q y) (fun y => by rw [Matrix.mul_assoc, hq.idem])]
  rw [← Matrix.mul_sum, hq.sum_eq, mul_one]

set_option maxHeartbeats 450000 in
-- The proof expands a short difference of matrix words and two Frobenius norms.
theorem local_pair_bound {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U : A → unitary M) (V : A → CornerUnitary Q) (u v : List A)
    {b : ℝ} (hc : ∀ a, ‖(U a : M) * Q - (V a).val‖ ≤ b) :
    ‖(word hQ hQQ V u).val - (word hQ hQQ V v).val‖ ≤
      ((u.length + v.length : ℕ) : ℝ) * b +
        ‖(((u.map U).prod : M) - ((v.map U).prod : M)) * Q‖ := by
  let X := (word hQ hQQ V u).val
  let Y := (word hQ hQQ V v).val
  let B := ((u.map U).prod : M) * Q
  let C := ((v.map U).prod : M) * Q
  have hm (l : List A) :
      (l.map (fun a => ‖(U a : M) * Q - (V a).val‖)).sum ≤ (l.length : ℝ) * b := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, add_comm ((l.length : ℝ) * b) b]
      exact add_le_add (hc a) ih
  have hl : ‖X - B‖ ≤ (u.length : ℝ) * b := by
    rw [norm_sub_rev]
    exact (word_right_error hQ hQQ U V u).trans (hm u)
  have hr : ‖C - Y‖ ≤ (v.length : ℝ) * b :=
    (word_right_error hQ hQQ U V v).trans (hm v)
  have he : X - Y = (X - B + (B - C)) + (C - Y) := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  change ‖X - Y‖ ≤ _ + _
  rw [he, Matrix.sub_mul, Nat.cast_add]
  have ht := (norm_add_le (X - B + (B - C)) (C - Y)).trans
    (add_le_add (norm_add_le (X - B) (B - C)) le_rfl)
  apply ht.trans
  calc
    _ ≤ (u.length : ℝ) * b + ‖B - C‖ + (v.length : ℝ) * b :=
      add_le_add (add_le_add hl le_rfl) hr
    _ = _ := by ring

theorem exists_envelope {q : Y → M} (hq : Partition q) (U : A → unitary M)
    (V : ∀ y, A → CornerUnitary (q y)) (u v : R → List A)
    (b : Y → ℝ) (hb : ∀ y, 0 ≤ b y)
    (hc : ∀ y a, ‖(U a : M) * q y - (V y a).val‖ ≤ b y)
    (l : ℕ) (hlen : ∀ r, (u r).length + (v r).length ≤ l) :
    ∃ e : Y → ℝ, (∀ y, 0 ≤ e y) ∧
      (∀ y r, ‖(word (hq.pos y).isHermitian (hq.idem y) (V y) (u r)).val -
        (word (hq.pos y).isHermitian (hq.idem y) (V y) (v r)).val‖ ^ 2 ≤ e y) ∧
      (∑ y, e y) = 2 * (l : ℝ) ^ 2 * (∑ y, b y ^ 2) +
        2 * ∑ r, ‖((u r |>.map U).prod : M) - ((v r |>.map U).prod : M)‖ ^ 2 := by
  let D (r : R) : M := ((u r |>.map U).prod : M) - ((v r |>.map U).prod : M)
  let e (y : Y) := 2 * (l : ℝ) ^ 2 * b y ^ 2 + 2 * ∑ r, ‖D r * q y‖ ^ 2
  refine ⟨e, fun y => by dsimp [e]; positivity, ?_, ?_⟩
  · intro y r
    have h := local_pair_bound (hq.pos y).isHermitian (hq.idem y) U (V y)
      (u r) (v r) (hc y)
    let a := (l : ℝ) * b y
    let c := ‖D r * q y‖
    have hL : (((u r).length + (v r).length : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlen r
    have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_right hL (hb y)) (le_refl c))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h' 2
    have hdc : c ^ 2 ≤ ∑ r', ‖D r' * q y‖ ^ 2 :=
      Finset.single_le_sum (fun r' _ => sq_nonneg ‖D r' * q y‖) (Finset.mem_univ r)
    change _ ≤ 2 * (l : ℝ) ^ 2 * b y ^ 2 + 2 * ∑ r', ‖D r' * q y‖ ^ 2
    have hh : (a + c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (a - c)]
    have ha : a ^ 2 = (l : ℝ) ^ 2 * b y ^ 2 := by simp only [a, mul_pow]
    linarith only [hsq, hh, hdc, ha]
  · change ∑ y, (2 * (l : ℝ) ^ 2 * b y ^ 2 + 2 * ∑ r, ‖D r * q y‖ ^ 2) = _
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Finset.sum_comm]
    simp_rw [projected_energy hq]
    rfl

end Papers.LowTotalDegree.BCSHalting.CornerWordTable
