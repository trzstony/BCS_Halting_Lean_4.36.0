import ExplicitCompiler

/-! Bit-level link from the executable comparison transpose mask to the
block columns of the repeated affine relation. -/

namespace HaltingLCS.WireMaskBits

open ExplicitCompiler

private theorem piece_lt (i : Nat) (u : Bool) :
    (if u then transposePiece (i % 3) else 0) < 4 := by
  unfold transposePiece
  repeat (first | decide | split)

private theorem testBit_add_four_lt (p q j : Nat) (hj : j < 2) :
    (p + 4 * q).testBit j = p.testBit j := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · have h : (p + 4 * q) % 2 = p % 2 := by omega
    simp [Nat.testBit_zero, h]
  · have h : ((p + 4 * q) / 2) % 2 = (p / 2) % 2 := by omega
    simp [Nat.testBit_add_one, Nat.testBit_zero, h]

/-- Column zero is present in slots zero and two; column one is present
in slots one and two. -/
theorem transposePiece_bit (slot j : Nat) (hs : slot < 3) (hj : j < 2) :
    (transposePiece slot).testBit j = (slot == 2 || slot == j) := by
  have hh : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hh with rfl | rfl | rfl <;> rcases hj' with rfl | rfl <;> decide

/-- The transpose is block diagonal, and the output bit at wire column
`2*i+j` is the mask bit `i` times exactly the local affine coefficient. -/
theorem transposeMask_bit (inc : List Nat) (s i j : Nat)
    (hi : i < inc.length) (hj : j < 2) :
    (transposeMask inc s).testBit (2 * i + j) =
      (s.testBit i && (inc[i] % 3 == 2 || inc[i] % 3 == j)) := by
  induction inc generalizing s i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      change (transposeMask (v :: vs) s).testBit j =
        (s.testBit 0 && (v % 3 == 2 || v % 3 == j))
      rw [transposeMask, testBit_add_four_lt _ _ _ hj]
      cases h : s.testBit 0
      · simp
      · simpa [h] using transposePiece_bit (v % 3) j (Nat.mod_lt _ (by decide)) hj
    | succ i =>
      let m := transposeMask vs (s / 2)
      let p := if s.testBit 0 then transposePiece (v % 3) else 0
      have hp : p < 4 := piece_lt v (s.testBit 0)
      have hdiv : (p + 4 * m) / 4 = m := by omega
      rw [show 2 * (i + 1) + j = (2 * i + j) + 2 by omega, Nat.testBit_add]
      change ((p + 4 * m) / 4).testBit (2 * i + j) =
        (s.testBit (i + 1) && (vs[i]'(by simpa using hi) % 3 == 2 ||
          vs[i]'(by simpa using hi) % 3 == j))
      rw [hdiv]
      simpa [m, Nat.testBit_div_two] using ih (s / 2) i (by simpa using hi)

/-- Exact XOR update in each physical bit of the second emitted name. -/
theorem shiftedMask_bit (inc : List Nat) (h s i j : Nat)
    (hi : i < inc.length) (hj : j < 2) :
    (h.xor (transposeMask inc s)).testBit (2 * i + j) =
      (h.testBit (2 * i + j) ^^
        (s.testBit i && (inc[i] % 3 == 2 || inc[i] % 3 == j))) := by
  change (h ^^^ transposeMask inc s).testBit (2 * i + j) = _
  rw [Nat.testBit_xor, transposeMask_bit inc s i j hi hj]

end HaltingLCS.WireMaskBits

#print axioms HaltingLCS.WireMaskBits.transposePiece_bit
#print axioms HaltingLCS.WireMaskBits.transposeMask_bit
#print axioms HaltingLCS.WireMaskBits.shiftedMask_bit
