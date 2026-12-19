module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitLinePacking
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Tactic

/-! Native point names, using exactly the little-endian base-field radix
order used by the canonical affine-line parameterization. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode

open Turing.MultiTapeTM
open BCSHalting CanonicalVerifierLines

abbrev PointWords := List (List Bool)

def pointWordsEncoding : PointWords ↪ List Bool := encList encBits

def nativePointCode (ws : PointWords) : ℕ := ofBits ws.flatten

theorem nativePointCode_polytime :
    ComputableInPolyTime nativePointCode pointWordsEncoding encNat := by
  unfold nativePointCode pointWordsEncoding
  exact ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.bitsFlatten ComputableInPolyTime.id')

private theorem ofBits_append' (u v : List Bool) :
    ofBits (u ++ v) = ofBits u + 2 ^ u.length * ofBits v := by
  induction u with
  | nil => simp [ofBits]
  | cons b bs ih =>
    change Nat.bit b (ofBits (bs ++ v)) =
      Nat.bit b (ofBits bs) + 2 ^ (bs.length + 1) * ofBits v
    rw [ih, pow_succ]
    simp only [Nat.bit_val]
    ring

theorem ofBits_flatten_ofFn {k n : ℕ} (ws : Fin n → List Bool)
    (hlen : ∀ i, (ws i).length = k) :
    nativePointCode (List.ofFn ws) = ∑ i : Fin n, ofBits (ws i) * (2 ^ k) ^ i.val := by
  induction n with
  | zero =>
    simp only [nativePointCode, List.ofFn_zero, List.flatten_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
    rfl
  | succ n ih =>
    change ofBits (List.ofFn ws).flatten = _
    rw [List.ofFn_succ, List.flatten_cons, ofBits_append', hlen, Fin.sum_univ_succ]
    change ofBits (ws 0) + 2 ^ k * nativePointCode (List.ofFn (fun i : Fin n => ws i.succ)) = _
    rw [ih _ (fun i => hlen i.succ)]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem nativePointCode_exact {F : Type} {k n : ℕ} (e : F ≃ Fin (2 ^ k))
    (word : F → List Bool) (hlen : ∀ a, (word a).length = k)
    (hword : ∀ a, ofBits (word a) = (e a).val) (x : Fin n → F) :
    nativePointCode (List.ofFn (fun i => word (x i))) =
      (pointLabel (n := n) e x).val := by
  rw [ofBits_flatten_ofFn _ (fun i => hlen (x i))]
  change (∑ i : Fin n, ofBits (word (x i)) * (2 ^ k) ^ i.val) =
    (finFunctionFinEquiv (e ∘ x)).val
  simp only [hword, finFunctionFinEquiv_apply, Function.comp_apply]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode
