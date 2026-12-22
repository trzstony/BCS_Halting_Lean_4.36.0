import Std

/-! The compact finite answer and column arithmetic needed to line up a
width-three row with the executable repeated affine emitter. No model of
measurements or entangled value is required for these finite identities. -/

namespace HaltingLCS.CompactAffineCore

/-- Fixed four-element Alice alphabet, enumerated by two free bits. -/
abbrev FreeBits := Bool × Bool

structure LegalBits (rhs : Bool) where
  a : Bool
  b : Bool
  c : Bool
  legal : (a ^^ b ^^ c) = rhs

def expand (rhs : Bool) (bits : FreeBits) : LegalBits rhs :=
  ⟨bits.1, bits.2, bits.1 ^^ bits.2 ^^ rhs, by
    rcases bits with ⟨a, b⟩
    cases a <;> cases b <;> cases rhs <;> decide⟩

def contract {rhs : Bool} (a : LegalBits rhs) : FreeBits := (a.a, a.b)

theorem contract_expand (rhs : Bool) (a : FreeBits) : contract (expand rhs a) = a := rfl

theorem expand_contract {rhs : Bool} (a : LegalBits rhs) : expand rhs (contract a) = a := by
  rcases a with ⟨a, b, c, h⟩
  cases a <;> cases b <;> cases c <;> cases rhs <;> first | rfl | contradiction

/-- Exact low bit first convention for two-bit words. -/
def toCode (b : FreeBits) : Fin 4 :=
  ⟨b.1.toNat + 2 * b.2.toNat, by rcases b with ⟨a, b⟩; cases a <;> cases b <;> decide⟩

def ofCode (n : Fin 4) : FreeBits := (n.val.testBit 0, n.val.testBit 1)

theorem ofCode_toCode (p : FreeBits) : ofCode (toCode p) = p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem toCode_ofCode (n : Fin 4) : toCode (ofCode n) = n := by
  obtain ⟨n, hn⟩ := n
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> apply Fin.ext <;> simp [toCode, ofCode, Nat.testBit_add_one] <;> decide

def select {rhs : Bool} (a : LegalBits rhs) (s : Fin 3) : Bool :=
  if s = 0 then a.a else if s = 1 then a.b else a.c

def requiredBit (rhs : Bool) (s : Fin 3) (a : FreeBits) : Bool :=
  if s = 0 then a.1 else if s = 1 then a.2 else a.1 ^^ a.2 ^^ rhs

/-- When the selected variable lies at the omitted slot, Bob's answer has
the original row sign as offset. At free slots there is no offset. -/
theorem select_expand (rhs : Bool) (s : Fin 3) (a : FreeBits) :
    select (expand rhs a) s = requiredBit rhs s a := rfl

/-- Accepted Bob answers are the exact projection of compact Alice
answers. The question x can be any row occurrence index. -/
def compactAccept (rhs : Bool) (s : Fin 3) (a : FreeBits) (b : Bool) : Prop :=
  b = requiredBit rhs s a

theorem compact_accept_iff {rhs : Bool} (s : Fin 3) (a : LegalBits rhs) (b : Bool) :
    compactAccept rhs s (contract a) b ↔ b = select a s := by
  rw [compactAccept, ← select_expand, expand_contract]

theorem compact_answer_unique (rhs : Bool) (s : Fin 3) (a : FreeBits) :
    ∃ b : Bool, compactAccept rhs s a b ∧
      ∀ b' : Bool, compactAccept rhs s a b' → b' = b :=
  ⟨requiredBit rhs s a, rfl, fun _ hb => hb⟩

/-- The emitter numbers occurrence i and its local coordinate j by radix
b*i+j; both incidence slots (b=3) and answer bits (b=2) use this convention. -/
def flatten {b n : Nat} (i : Fin n) (j : Fin b) : Fin (b * n) :=
  ⟨b * i.val + j.val, by
    have h₁ := Nat.mul_le_mul_left b (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ] at h₁
    omega⟩

def rowIndex {b n : Nat} (hb : 0 < b) (p : Fin (b * n)) : Fin n :=
  ⟨p.val / b, (Nat.div_lt_iff_lt_mul hb).2 (by simp [Nat.mul_comm])⟩

def slotIndex {b n : Nat} (hb : 0 < b) (p : Fin (b * n)) : Fin b :=
  ⟨p.val % b, Nat.mod_lt _ hb⟩

theorem rowIndex_flatten {b n : Nat} (hb : 0 < b) (i : Fin n) (j : Fin b) :
    rowIndex hb (flatten i j) = i := by
  apply Fin.ext
  change (b * i.val + j.val) / b = i.val
  rw [Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem slotIndex_flatten {b n : Nat} (hb : 0 < b) (i : Fin n) (j : Fin b) :
    slotIndex hb (flatten i j) = j := by
  apply Fin.ext
  change (b * i.val + j.val) % b = j.val
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]

theorem flatten_rowIndex_slotIndex {b n : Nat} (hb : 0 < b) (p : Fin (b * n)) :
    flatten (rowIndex hb p) (slotIndex hb p) = p :=
  Fin.ext (Nat.div_add_mod p.val b)

end HaltingLCS.CompactAffineCore

#print axioms HaltingLCS.CompactAffineCore.expand_contract
#print axioms HaltingLCS.CompactAffineCore.toCode_ofCode
#print axioms HaltingLCS.CompactAffineCore.compact_accept_iff
#print axioms HaltingLCS.CompactAffineCore.rowIndex_flatten
#print axioms HaltingLCS.CompactAffineCore.slotIndex_flatten
#print axioms HaltingLCS.CompactAffineCore.flatten_rowIndex_slotIndex
