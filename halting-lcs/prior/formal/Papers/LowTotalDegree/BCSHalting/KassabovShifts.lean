module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Opposite
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.Kassabov
set_option linter.style.whitespace false

variable {R : Type*} [Ring R]

/-- A boundary-aware cancellation identity from the three shift relations.
N is the greatest row index, so the nilpotence order is N+1. -/
theorem cancel_right (x y : R) (N : ℕ) (hx : x ^ (N+1) = 0)
    (hxy : x*y + y^N*x^N = 1)
    (l k m : ℕ) (hl : l ≤ N+1) (hm : l ≤ m) :
    x^k * y^l * x^m = y^(l-k) * x^(m+(k-l)) := by
  induction l generalizing k m with
  | zero => simp [← pow_add, Nat.add_comm]
  | succ l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hstep : x*y = 1 - y^N*x^N := eq_sub_of_add_eq hxy
      have hnil : x^N * y^l * x^m = 0 := by
        rw [ih N m (by omega) (by omega)]
        have ha : l - N = 0 := by omega
        have hb : m+(N-l) = (N+1)+(m-l-1) := by omega
        rw [ha, pow_zero, one_mul, hb, pow_add, hx, zero_mul]
      calc
        _ = x^k * (x*y) * y^l * x^m := by
          rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = x^k * y^l * x^m - x^k * y^N * (x^N * y^l * x^m) := by
          rw [hstep]; noncomm_ring
        _ = x^k * y^l * x^m := by rw [hnil, mul_zero, sub_zero]
        _ = _ := by
          rw [ih k m (by omega) (by omega)]
          congr 2 <;> omega

/-- Cancellation on the other side follows in the opposite ring. -/
theorem cancel_left (x y : R) (N : ℕ) (hy : y ^ (N+1) = 0)
    (hxy : x*y + y^N*x^N = 1)
    (l k m : ℕ) (hl : l ≤ N+1) (hm : l ≤ m) :
    y^m * x^l * y^k = y^(m+(k-l)) * x^(l-k) := by
  have hx' : (MulOpposite.op y)^(N+1) = 0 := by
    simpa only [MulOpposite.op_pow, MulOpposite.op_zero] using congrArg MulOpposite.op hy
  have hxy' : MulOpposite.op y * MulOpposite.op x + (MulOpposite.op x)^N * (MulOpposite.op y)^N =
      1 := by
    simpa only [MulOpposite.op_add, MulOpposite.op_mul,
      MulOpposite.op_pow,
      MulOpposite.op_one] using congrArg MulOpposite.op hxy
  have h := cancel_right (MulOpposite.op y) (MulOpposite.op x) N hx' hxy' l k m hl hm
  simpa only [MulOpposite.unop_pow, MulOpposite.unop_mul, MulOpposite.unop_op,
    mul_assoc] using congrArg MulOpposite.unop h

def corner (x y : R) : R := 1 - y*x

def entry (x y : R) (i j : ℕ) : R := y^i * corner x y * x^j

theorem corner_y (x y : R) (N : ℕ)
    (hy : y^(N+1) = 0) (hxy : x*y + y^N*x^N = 1) :
    corner x y * y = 0 := by
  have hstep : x*y = 1 - y^N*x^N := eq_sub_of_add_eq hxy
  calc
    _ = y - y*(x*y) := by dsimp [corner]; noncomm_ring
    _ = y^(N+1)*x^N := by rw [hstep, pow_succ']; noncomm_ring
    _ = 0 := by rw [hy, zero_mul]

theorem x_corner (x y : R) (N : ℕ)
    (hx : x^(N+1) = 0) (hxy : x*y + y^N*x^N = 1) :
    x * corner x y = 0 := by
  have hstep : x*y = 1 - y^N*x^N := eq_sub_of_add_eq hxy
  calc
    _ = x - (x*y)*x := by dsimp [corner]; noncomm_ring
    _ = y^N*x^(N+1) := by rw [hstep, pow_succ]; noncomm_ring
    _ = 0 := by rw [hx, mul_zero]

theorem entry_sub (x y : R) (i j : ℕ) :
    entry x y i j = y^i*x^j - y^(i+1)*x^(j+1) := by
  rw [entry, corner, pow_succ, pow_succ']
  noncomm_ring

theorem left_shift (x y : R) (N : ℕ)
    (hy : y^(N+1) = 0) (hxy : x*y + y^N*x^N = 1)
    (i j : ℕ) (hi : i < N) :
    x * entry x y (i+1) j = entry x y i j := by
  have aux (a b : ℕ) (ha : a ≤ N) :
      x * y^(a+1) * x^b = y^a*x^b - y^N*x^(N-a+b) := by
    have hstep : x*y = 1 - y^N*x^N := eq_sub_of_add_eq hxy
    have hc := cancel_left x y N hy hxy N a N (by omega) (by omega)
    rw [show a-N = 0 by omega, Nat.add_zero] at hc
    calc
      _ = (x*y)*y^a*x^b := by rw [pow_succ']; noncomm_ring
      _ = y^a*x^b - (y^N*x^N*y^a)*x^b := by rw [hstep]; noncomm_ring
      _ = _ := by rw [hc, mul_assoc, ← pow_add]
  rw [entry_sub, entry_sub]
  simp only [mul_sub, ← mul_assoc]
  rw [aux i j (by omega), aux (i+1) (j+1) (by omega)]
  rw [show N-(i+1)+(j+1) = N-i+j by omega]
  abel

theorem left_shift_boundary (x y : R) (N : ℕ)
    (hx : x^(N+1) = 0) (hxy : x*y + y^N*x^N = 1) (j : ℕ) :
    x * entry x y 0 j = 0 := by
  simp [entry, ← mul_assoc, x_corner x y N hx hxy]

theorem left_shift_pow (x y : R) (N : ℕ)
    (hx : x^(N+1) = 0) (hy : y^(N+1) = 0) (hxy : x*y + y^N*x^N = 1)
    (j k l : ℕ) (hk : k ≤ N) :
    x^j * entry x y k l = if j ≤ k then entry x y (k-j) l else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ih]
    by_cases h : j ≤ k
    · rw [ite_eq_left h]
      by_cases hj : j = k
      · subst j
        rw [Nat.sub_self, left_shift_boundary x y N hx hxy, ite_eq_right (by omega)]
      · have hh : k-j = (k-j-1)+1 := by omega
        rw [hh, left_shift x y N hy hxy _ _ (by omega), ite_eq_left (by omega)]
        congr 1
    · rw [ite_eq_right h, mul_zero, ite_eq_right (by omega)]

theorem corner_idem (x y : R) (N : ℕ)
    (hy : y^(N+1) = 0) (hxy : x*y + y^N*x^N = 1) :
    corner x y * corner x y = corner x y := by
  conv_lhs => arg 2; unfold corner
  rw [mul_sub, mul_one, ← mul_assoc, corner_y x y N hy hxy, zero_mul, sub_zero]

theorem entry_matrix_mul (x y : R) (N : ℕ)
    (hx : x^(N+1) = 0) (hy : y^(N+1) = 0) (hxy : x*y + y^N*x^N = 1)
    (i j k l : ℕ) (hk : k ≤ N) :
    entry x y i j * entry x y k l = if j = k then entry x y i l else 0 := by
  conv_lhs => arg 1; unfold entry
  rw [mul_assoc, left_shift_pow x y N hx hy hxy j k l hk]
  by_cases hj : j = k
  · subst j
    rw [ite_eq_left (le_refl _), ite_eq_left rfl, Nat.sub_self]
    simp only [entry, pow_zero, one_mul, ← mul_assoc]
    rw [mul_assoc (y^i), corner_idem x y N hy hxy]
  · rw [ite_eq_right hj]
    by_cases hh : j ≤ k
    · rw [ite_eq_left hh, show k-j = 1+(k-j-1) by omega, entry, pow_add, pow_one]
      simp only [← mul_assoc]
      rw [mul_assoc (y^i) (corner x y) y, corner_y x y N hy hxy]
      simp
    · rw [ite_eq_right hh, mul_zero]

theorem diagonal_sum (x y : R) (N : ℕ) (hx : x^(N+1) = 0) :
    (∑ i : Fin (N+1), entry x y i.val i.val) = 1 := by
  have telescope (L : ℕ) :
      (∑ i : Fin L, entry x y i.val i.val) = 1 - y^L*x^L := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, entry_sub]
      abel
  rw [telescope, hx, mul_zero, sub_zero]

end Papers.LowTotalDegree.BCSHalting.Kassabov
