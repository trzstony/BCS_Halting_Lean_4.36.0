module

public import Papers.LowTotalDegree.TupleBinaryOperationCost
import Mathlib.Tactic

/-! Field setup in the same coefficient-charge model as the charged verifier.
This includes constructing candidate and trial-divisor lists, dense remainder
arithmetic and comparison of all remainder coefficients. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset

variable {e k : ℕ}

/-- One trial materializes its remainder once, then compares all coefficients.
The initial e+1 charge accounts for materializing the monic divisor. -/
def chargedMonicTrial (b : Vector (ZMod 2) e) (he : e ≤ k + 1)
    (v : Vector (ZMod 2) (k + 1)) : Bool × ℕ :=
  let r := countedRemainderLoop (b.push 1).get (k + 1 - e) (by omega) v
  (!decide (∀ i : Fin (k + 1), r.1.get i = 0), r.2 + (k + 1) + (e + 1))

theorem chargedMonicTrial_exact (b : Vector (ZMod 2) e) (he : e ≤ k + 1)
    (v : Vector (ZMod 2) (k + 1)) :
    (chargedMonicTrial b he v).1 = !vectorMonicDivides (b.push 1).get he v := by
  unfold chargedMonicTrial vectorMonicDivides vectorRemainder
  dsimp only
  rw [(countedRemainderLoop_exact _ _ _ _).1]

theorem chargedMonicTrial_cost (b : Vector (ZMod 2) e) (he : e ≤ k + 1)
    (v : Vector (ZMod 2) (k + 1)) :
    (chargedMonicTrial b he v).2 ≤ 5 * (k + 1)^2 := by
  unfold chargedMonicTrial
  dsimp only
  rw [(countedRemainderLoop_exact _ _ _ _).2]
  have hh := Nat.mul_le_mul_right (2 * (k + 1)) (Nat.sub_le (k + 1) e)
  nlinarith

/-- For a candidate modulus, enumerate the same trial divisors, stopping
as soon as any one divides the candidate. -/
def chargedCheckModulus (k : ℕ) (v : Vector (ZMod 2) (k + 1)) : Bool × ℕ :=
  let t := countedAll (fun j : Fin (k / 2 + 1) =>
    if j.val = 0 then (true, 0) else
      let tails := chargedBinaryTails j.val
      let tests := countedAll
        (fun b => chargedMonicTrial b (by have := j.isLt; omega) v) tails.1
      (tests.1, tails.2 + tests.2)) (List.finRange (k / 2 + 1))
  (t.1, t.2 + (k / 2 + 1))

theorem chargedCheckModulus_exact (k : ℕ) (v : Vector (ZMod 2) (k + 1)) :
    (chargedCheckModulus k v).1 = checkBinaryModulus k v := by
  simp only [chargedCheckModulus, checkBinaryModulus, countedAll_exact]
  congr 1
  funext j
  by_cases hj : j.val = 0 <;>
    simp [hj, chargedBinaryTails_exact, chargedMonicTrial_exact]

theorem chargedCheckModulus_cost (k : ℕ) (v : Vector (ZMod 2) (k + 1)) :
    (chargedCheckModulus k v).2 ≤ 14 * (k + 1)^3 * 2^k := by
  let test (j : Fin (k / 2 + 1)) :=
    if j.val = 0 then (true, 0) else
      let tails := chargedBinaryTails j.val
      let tests := countedAll
        (fun b => chargedMonicTrial b (by have := j.isLt; omega) v) tails.1
      (tests.1, tails.2 + tests.2)
  have ht (j : Fin (k / 2 + 1)) : (test j).2 ≤ 13 * (k + 1)^2 * 2^k := by
    have hjle : j.val ≤ k := by have := j.isLt; omega
    by_cases hj : j.val = 0
    · simp only [test, ite_eq_left hj, Nat.zero_le]
    · simp only [test, ite_eq_right hj]
      have hr : (countedAll
          (fun b => chargedMonicTrial b (by have := j.isLt; omega) v)
          (chargedBinaryTails j.val).1).2 ≤ 2 ^ j.val * (5 * (k + 1)^2) := by
        refine (countedAll_cost _ _).trans ?_
        refine (list_sum_map_le _ _ (5 * (k + 1)^2) ?_).trans ?_
        · intro b _
          apply chargedMonicTrial_cost
        · rw [chargedBinaryTails_exact, binaryTailVectors_length]
      calc
        _ ≤ 8 * (j.val + 1)^2 * 2 ^ j.val + 2 ^ j.val * (5 * (k + 1)^2) :=
          Nat.add_le_add (chargedBinaryTails_cost _) hr
        _ ≤ 8 * (k + 1)^2 * 2 ^ k + 2 ^ k * (5 * (k + 1)^2) := by
          have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hjle
          exact Nat.add_le_add (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hjle) 2)) hp)
            (Nat.mul_le_mul_right _ hp)
        _ = _ := by ring
  have hc : (countedAll test (List.finRange (k / 2 + 1))).2 ≤
      (k / 2 + 1) * (13 * (k + 1)^2 * 2^k) := by
    have hh := (countedAll_cost test (List.finRange (k / 2 + 1))).trans
      (list_sum_map_le _ (List.finRange (k / 2 + 1)) _ fun j _ => ht j)
    simpa only [List.length_finRange] using hh
  change (countedAll test (List.finRange (k / 2 + 1))).2 + (k / 2 + 1) ≤ _
  have hk : k / 2 + 1 ≤ k + 1 := by omega
  have hk' : k + 1 ≤ (k + 1)^3 * 2^k := by
    apply (Nat.le_mul_of_pos_right _ (show 0 < (k + 1)^2 by positivity)).trans
    rw [← pow_succ']
    exact Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ (k + 1) * (13 * (k + 1)^2 * 2^k) + (k + 1) :=
      Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ hk)) hk
    _ ≤ (k + 1) * (13 * (k + 1)^2 * 2^k) + (k + 1)^3 * 2^k :=
      Nat.add_le_add_left hk' _
    _ = _ := by ring

/-- Search the actual monic candidate list, charging materialization of all
candidates and only those candidate checks visited before the search stops. -/
def chargedSearchModulus (k : ℕ) : Option (Vector (ZMod 2) (k + 1)) × ℕ :=
  let tails := chargedBinaryTails k
  let q := countedFind (chargedCheckModulus k) (tails.1.map (fun b => b.push 1))
  (q.1, tails.2 + tails.1.length * (k + 1) + q.2)

theorem chargedSearchModulus_exact (k : ℕ) :
    (chargedSearchModulus k).1 = searchBinaryModulus k := by
  simp [chargedSearchModulus, searchBinaryModulus, chargedBinaryTails_exact,
    countedFind_exact, chargedCheckModulus_exact]

theorem chargedSearchModulus_cost (k : ℕ) :
    (chargedSearchModulus k).2 ≤ 23 * (k + 1)^3 * (2^k)^2 := by
  unfold chargedSearchModulus
  dsimp only
  rw [chargedBinaryTails_exact]
  have hl (xs : List (Vector (ZMod 2) (k + 1))) :
      (countedFind (chargedCheckModulus k) xs).2 ≤ xs.length * (14 * (k + 1)^3 * 2^k) :=
    (countedFind_cost _ _).trans (list_sum_map_le _ _ _ fun a _ => chargedCheckModulus_cost k a)
  have ht := Nat.le_mul_of_pos_right ((k + 1)^2) (show 0 < k + 1 by omega)
  have hu : (k + 1)^2 ≤ (k + 1)^3 := by simpa only [← pow_succ] using ht
  have hp : k + 1 ≤ (k + 1)^3 := by nlinarith
  have hm (a : ℕ) : a ≤ a * 2^k := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ 8 * (k + 1)^2 * 2^k + (binaryTailVectors k).length * (k + 1) +
        ((binaryTailVectors k).map (fun b => b.push 1)).length * (14 * (k + 1)^3 * 2^k) :=
      Nat.add_le_add (Nat.add_le_add_right (chargedBinaryTails_cost k) _) (hl _)
    _ ≤ (8 * (k + 1)^3 * 2^k) * 2^k + ((k + 1)^3 * 2^k) * 2^k +
        2^k * (14 * (k + 1)^3 * 2^k) := by
      rw [List.length_map, binaryTailVectors_length]
      refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
      · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)).trans (hm _)
      · rw [mul_comm (2^k) (k + 1)]
        exact (Nat.mul_le_mul_right _ hp).trans (hm _)
    _ = _ := by ring

theorem chosenSearchModulusCharge {h s : ℕ} (hs : s ≤ h) :
    (chargedSearchModulus (fieldExponent h s)).2 ≤ 23 * (25600 * (h + 1))^5 := by
  let E := fieldExponent h s
  let Q := 25600 * (h + 1)
  have hq : 2 ^ E ≤ Q := (fieldPower_linear hs).le
  have he : E + 1 ≤ Q := (Nat.succ_le_of_lt E.lt_two_pow_self).trans hq
  change (chargedSearchModulus E).2 ≤ 23 * Q^5
  calc
    _ ≤ 23 * (E + 1)^3 * (2^E)^2 := chargedSearchModulus_cost E
    _ ≤ 23 * Q^3 * Q^2 := Nat.mul_le_mul
      (Nat.mul_le_mul_left 23 (Nat.pow_le_pow_left he 3)) (Nat.pow_le_pow_left hq 2)
    _ = _ := by ring

end Papers.LowTotalDegree.Tuple
