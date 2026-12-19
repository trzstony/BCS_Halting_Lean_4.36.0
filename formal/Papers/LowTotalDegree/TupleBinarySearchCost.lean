module

public import Papers.LowTotalDegree.TupleBinaryModulusSearch
import Mathlib.Tactic

/-! Explicit cost instrumentation of the actual modulus search. Costs count
the polynomial divisibility calls and the conservative charged coefficient
operations of the same materialized remainder implementation. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset

variable {A : Type}

def countedAll (test : A → Bool × ℕ) : List A → Bool × ℕ
  | [] => (true, 0)
  | a :: xs =>
      let b := test a
      if b.1 then
        let rest := countedAll test xs
        (rest.1, b.2 + rest.2)
      else (false, b.2)

def countedFind (test : A → Bool × ℕ) : List A → Option A × ℕ
  | [] => (none, 0)
  | a :: xs =>
      let b := test a
      if b.1 then (some a, b.2)
      else
        let rest := countedFind test xs
        (rest.1, b.2 + rest.2)

theorem countedAll_exact (test : A → Bool × ℕ) (xs : List A) :
    (countedAll test xs).1 = xs.all (fun a => (test a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : (test a).1 = true <;> simp [countedAll, h, ih]

theorem countedFind_exact (test : A → Bool × ℕ) (xs : List A) :
    (countedFind test xs).1 = xs.find? (fun a => (test a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : (test a).1 = true <;> simp [countedFind, h, ih]

theorem countedAll_cost (test : A → Bool × ℕ) (xs : List A) :
    (countedAll test xs).2 ≤ (xs.map (fun a => (test a).2)).sum := by
  induction xs with
  | nil => simp [countedAll]
  | cons a xs ih =>
    by_cases h : (test a).1 = true <;> simp [countedAll, h, ih]

theorem countedFind_cost (test : A → Bool × ℕ) (xs : List A) :
    (countedFind test xs).2 ≤ (xs.map (fun a => (test a).2)).sum := by
  induction xs with
  | nil => simp [countedFind]
  | cons a xs ih =>
    by_cases h : (test a).1 = true <;> simp [countedFind, h, ih]

theorem list_sum_map_le (f : A → ℕ) (xs : List A) (C : ℕ) (hC : ∀ a ∈ xs, f a ≤ C) :
    (xs.map f).sum ≤ xs.length * C := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hC a (by simp)
    have hx := ih (fun b hb => hC b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Same test as `checkBinaryModulus`, also returning the number of actual
trial-divisor calls completed before the search stops. -/
def checkBinaryModulusCounted (k : ℕ) (v : Vector (ZMod 2) (k + 1)) : Bool × ℕ :=
  countedAll (fun e : Fin (k / 2 + 1) =>
    if e.val = 0 then (true, 0) else
      countedAll (fun q : Vector (ZMod 2) e.val =>
        (!vectorMonicDivides (q.push 1).get (by have := e.isLt; omega) v, 1))
          (binaryTailVectors e.val)) (List.finRange (k / 2 + 1))

theorem checkBinaryModulusCounted_exact (k : ℕ) (v : Vector (ZMod 2) (k + 1)) :
    (checkBinaryModulusCounted k v).1 = checkBinaryModulus k v := by
  rw [checkBinaryModulusCounted, checkBinaryModulus, countedAll_exact]
  congr 1
  funext e
  by_cases h : e.val = 0 <;> simp [h, countedAll_exact]

private theorem sum_finRange_exact (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ j, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.finRange_succ, List.map_map, Function.comp_def, ih, Fin.sum_univ_succ]

theorem checkBinaryModulusCounted_cost (k : ℕ) (v : Vector (ZMod 2) (k + 1)) :
    (checkBinaryModulusCounted k v).2 ≤ 2 ^ k := by
  unfold checkBinaryModulusCounted
  refine (countedAll_cost _ _).trans ?_
  let f (e : Fin (k / 2 + 1)) : ℕ :=
    (if e.val = 0 then (true, 0) else
      countedAll (fun q : Vector (ZMod 2) e.val =>
        (!vectorMonicDivides (q.push 1).get (by have := e.isLt; omega) v, 1))
          (binaryTailVectors e.val)).2
  have hf (e : Fin (k / 2 + 1)) : f e ≤ 2 ^ e.val := by
    by_cases he : e.val = 0
    · have hz : e = 0 := Fin.ext he
      simp [f, hz]
    · simp only [f, ite_eq_right he]
      refine (countedAll_cost _ _).trans ?_
      simpa only [binaryTailVectors_length, mul_one] using
        (list_sum_map_le (fun _ : Vector (ZMod 2) e.val => 1) (binaryTailVectors e.val) 1
          (fun _ _ => le_rfl))
  change ((List.finRange (k / 2 + 1)).map f).sum ≤ _
  by_cases hk : k = 0
  · subst k
    simp [f, List.finRange_succ]
  · have he : k / 2 + 1 ≤ k := by omega
    rw [sum_finRange_exact]
    have hSum (n : ℕ) : (∑ j ∈ range n, 2 ^ j) ≤ 2 ^ n := by
      have h := sum_binary_modulus_tails n
      omega
    calc
      _ ≤ ∑ j ∈ range (k / 2 + 1), 2 ^ j := by
        -- Both finite lists range over the same indices.
        rw [← Fin.sum_univ_eq_sum_range (fun j => (2 : ℕ) ^ j)]
        exact Finset.sum_le_sum fun e _ => hf e
      _ ≤ 2 ^ (k / 2 + 1) := hSum _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he

def searchBinaryModulusCounted (k : ℕ) : Option (Vector (ZMod 2) (k + 1)) × ℕ :=
  countedFind (checkBinaryModulusCounted k) ((binaryTailVectors k).map (fun v => v.push 1))

theorem searchBinaryModulusCounted_exact (k : ℕ) :
    (searchBinaryModulusCounted k).1 = searchBinaryModulus k := by
  simp [searchBinaryModulusCounted, searchBinaryModulus, countedFind_exact,
    checkBinaryModulusCounted_exact]

theorem searchBinaryModulusCounted_cost (k : ℕ) :
    (searchBinaryModulusCounted k).2 ≤ (2 ^ k) ^ 2 := by
  unfold searchBinaryModulusCounted
  refine (countedFind_cost _ _).trans ?_
  have h := list_sum_map_le (fun v => (checkBinaryModulusCounted k v).2)
    ((binaryTailVectors k).map (fun v => v.push 1)) (2 ^ k)
    (fun v _ => checkBinaryModulusCounted_cost k v)
  simpa only [List.length_map, binaryTailVectors_length, pow_two] using h

/-- Charge one multiply and one subtraction at every position of every
remainder step, including no-op positions. This instrumented loop has exactly
the same materialized coefficients as the original program. -/
def countedRemainderLoop {e k : ℕ} (b : Fin (e + 1) → ZMod 2) :
    (t : ℕ) → e + t ≤ k + 1 → Vector (ZMod 2) (k + 1) → Vector (ZMod 2) (k + 1) × ℕ
  | 0, _, v => (v, 0)
  | t + 1, ht, v =>
    let rest := countedRemainderLoop b t (by omega) (Vector.ofFn (wireCancel b t (by omega) v.get))
    (rest.1, rest.2 + 2 * (k + 1))

theorem countedRemainderLoop_exact {e k : ℕ} (b : Fin (e + 1) → ZMod 2)
    (t : ℕ) (ht : e + t ≤ k + 1) (v : Vector (ZMod 2) (k + 1)) :
    (countedRemainderLoop b t ht v).1 = vectorRemainderLoop b t ht v ∧
      (countedRemainderLoop b t ht v).2 = t * (2 * (k + 1)) := by
  induction t generalizing v with
  | zero => simp [countedRemainderLoop, vectorRemainderLoop]
  | succ t ih => simp [countedRemainderLoop, vectorRemainderLoop, ih, Nat.succ_mul]

/-- A polynomial bound on coefficient-operation charges in the actual
modulus setup, even using trial division rather than a faster algorithm. -/
theorem searchedModulus_coefficient_charge {h s : ℕ} (hs : s ≤ h) :
    (searchBinaryModulusCounted (fieldExponent h s)).2 * (2 * (fieldExponent h s + 1) ^ 2) ≤
      2 * (25600 * (h + 1)) ^ 4 := by
  let E := fieldExponent h s
  let B := 25600 * (h + 1)
  have hq : 2 ^ E ≤ B := (fieldPower_linear hs).le
  have he : E + 1 ≤ B := (Nat.succ_le_of_lt E.lt_two_pow_self).trans hq
  calc
    _ ≤ (2 ^ E) ^ 2 * (2 * B ^ 2) := Nat.mul_le_mul (searchBinaryModulusCounted_cost E)
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left he 2))
    _ ≤ B ^ 2 * (2 * B ^ 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2)
    _ = _ := by dsimp only [B]; ring

end Papers.LowTotalDegree.Tuple
