module

public import Lean

/-! Local answer coding for the three-variable equations in main.tex.
A row has exactly two freely reported bits, even for its inhomogeneous equation. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

universe u

/-- The three slots of the verifier's row are distinct input variables. -/
structure ThreeVariableRow (Var : Type u) where
  v₀ : Var
  v₁ : Var
  v₂ : Var
  distinct₀₁ : v₀ ≠ v₁
  distinct₀₂ : v₀ ≠ v₂
  distinct₁₂ : v₁ ≠ v₂
  rhs : Bool

def parity3 (a : Bool × Bool × Bool) : Bool :=
  Bool.xor (Bool.xor a.1 a.2.1) a.2.2

def LegalThreeAnswer (rhs : Bool) := {a : Bool × Bool × Bool // parity3 a = rhs}

def decodeThreeAnswer (rhs : Bool) (bits : Bool × Bool) : LegalThreeAnswer rhs :=
  ⟨(bits.1, bits.2, Bool.xor (Bool.xor bits.1 bits.2) rhs), by
    obtain ⟨a, b⟩ := bits
    cases a <;> cases b <;> cases rhs <;> rfl⟩

def encodeThreeAnswer (rhs : Bool) (a : LegalThreeAnswer rhs) : Bool × Bool :=
  (a.val.1, a.val.2.1)

theorem encode_decodeThreeAnswer (rhs : Bool) (bits : Bool × Bool) :
    encodeThreeAnswer rhs (decodeThreeAnswer rhs bits) = bits := by
  cases bits
  rfl

theorem decode_encodeThreeAnswer (rhs : Bool) (a : LegalThreeAnswer rhs) :
    decodeThreeAnswer rhs (encodeThreeAnswer rhs a) = a := by
  obtain ⟨⟨x, y, z⟩, h⟩ := a
  subst rhs
  cases x <;> cases y <;> cases z <;> rfl

def responseAtSlot (a : Bool × Bool × Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => a.1
  | ⟨1, _⟩ => a.2.1
  | ⟨_ + 2, _⟩ => a.2.2

/-- Using the two-bit code preserves every checked value at the verifier's three slots. -/
theorem responseAtSlot_decode_encode (rhs : Bool) (a : LegalThreeAnswer rhs) (i : Fin 3) :
    responseAtSlot (decodeThreeAnswer rhs (encodeThreeAnswer rhs a)).val i =
      responseAtSlot a.val i := by rw [decode_encodeThreeAnswer]

end Papers.LowTotalDegree.BCSHalting
