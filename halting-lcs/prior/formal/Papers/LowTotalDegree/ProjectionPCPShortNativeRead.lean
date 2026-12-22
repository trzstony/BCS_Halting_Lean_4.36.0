module

public import Papers.LowTotalDegree.ProjectionPCPShortVerifier
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldLabel
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Tactic

/-! Native emission of the four projected answer bits of a short-game
question pair. The finite truth table is exactly the one in the verifier. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeRead

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPShortVerifier ProjectionPCPShortTables
open ProjectionPCPFieldBitNativeFieldLabel

abbrev KindWire := Bool ⊕ ((Bool × Bool) ⊕ Bool)

def kindEncoding : KindWire ↪ List Bool :=
  encSum encBool (encSum (encPair encBool encBool) encBool)

def nativeSlotRead (k : KindWire) (a : Fin 4) (t : Fin 3) : Bool :=
  nativeFieldBit (match k with
    | .inl false => evenTriple a t
    | .inl true => parityEquality a 0
    | .inr (.inl (o₁, o₂)) => andEquation (binaryBit.symm o₁) (binaryBit.symm o₂) a t
    | .inr (.inr o) => zeroProduct (binaryBit.symm o) a ⟨t.val % 2, Nat.mod_lt _ (by decide)⟩)

def column (p : KindWire × Fin 3) : List Bool :=
  List.ofFn (fun a => nativeSlotRead p.1 a p.2)

theorem column_polytime :
    ComputableInPolyTime column (encPair kindEncoding (encFinEnum (Fin 3))) encBits :=
  .of_finite _

variable {Name : Type} {I : Name → Type}

def kindWire : AliceQuestion I → KindWire
  | .uniform _ _ | .repair _ _ => .inl false
  | .tested c =>
    match c.kind with
    | .equality => .inl true
    | .product o₁ o₂ => .inr (.inl (nativeFieldBit o₁, nativeFieldBit o₂))
    | .zero o => .inr (.inr (nativeFieldBit o))

theorem arity_le (q : AliceQuestion I) : q.arity ≤ 3 := by
  cases q with
  | uniform => exact le_rfl
  | repair => exact le_rfl
  | tested c =>
    obtain ⟨k, p⟩ := c
    cases k with
    | equality | zero _ => exact (by decide : 2 ≤ 3)
    | product _ _ => exact le_rfl

theorem nativeSlotRead_exact (q : AliceQuestion I) (a : Fin 4) (i : Fin q.arity) :
    nativeSlotRead (kindWire q) a (Fin.castLE (arity_le q) i) = nativeFieldBit (q.read a i) := by
  cases q with
  | uniform => rfl
  | repair => rfl
  | tested c =>
    obtain ⟨k, p⟩ := c
    cases k with
    | equality => rfl
    | product o₁ o₂ =>
      change nativeFieldBit (andEquation (binaryBit.symm (binaryBit o₁))
        (binaryBit.symm (binaryBit o₂)) a (Fin.castLE _ i)) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    | zero o =>
      change nativeFieldBit (zeroProduct (binaryBit.symm (binaryBit o)) a
        ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) = _
      rw [Equiv.symm_apply_apply]
      have hi : i.val % 2 = i.val := Nat.mod_eq_of_lt i.isLt
      have he : (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = i := Fin.ext hi
      rw [he]
      rfl

theorem column_exact (q : AliceQuestion I) (i : Fin q.arity) :
    column (kindWire q, Fin.castLE (arity_le q) i) =
      List.ofFn (fun a => nativeFieldBit (projectedBit q (q.position i) a)) := by
  unfold column
  apply congrArg List.ofFn
  funext a
  rw [nativeSlotRead_exact, projectedBit_at]

end Papers.LowTotalDegree.ProjectionPCPShortNativeRead
