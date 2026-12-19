module

public import Papers.LowTotalDegree.ProjectionPCPShortTables
public import Papers.LowTotalDegree.BCSHalting.RecoveryOrderedBLR
import Mathlib.Tactic

/-! Two answer bits for Alice and one for Bob. The hidden slot is recovered
from the pair of questions, not sent as part of Alice's question. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPShortVerifier

open ProjectionPCPShortTables
open BCSHalting.RecoveryPuncturedDesign

inductive Kind where
  | equality
  | product (offset₁ offset₂ : Bit)
  | zero (offset : Bit)
  deriving DecidableEq

abbrev Kind.arity : Kind → ℕ
  | .equality | .zero _ => 2
  | .product _ _ => 3

def Kind.read (k : Kind) : Fin 4 → Fin k.arity → Bit :=
  match k with
  | .equality => parityEquality
  | .product a b => andEquation a b
  | .zero a => zeroProduct a

def Kind.legal (k : Kind) : (Fin k.arity → Bit) → Prop :=
  match k with
  | .equality => fun x => x 0 = x 1
  | .product a b => fun x => x 2 = (x 0 + a) * (x 1 + b)
  | .zero a => fun x => x 0 * (x 1 + a) = 0

theorem Kind.read_legal (k : Kind) (a : Fin 4) : k.legal (k.read a) := by
  cases k with
  | equality => exact parityEquality_legal a
  | product o₁ o₂ => exact andEquation_legal o₁ o₂ a
  | zero o => exact zeroProduct_legal o a

theorem Kind.read_complete (k : Kind) (x : Fin k.arity → Bit) (h : k.legal x) :
    ∃ a : Fin 4, k.read a = x := by
  cases k with
  | equality => exact parityEquality_complete x h
  | product o₁ o₂ => exact andEquation_complete o₁ o₂ x h
  | zero o => exact zeroProduct_complete o x h

variable {Name : Type} (I : Name → Type)

abbrev Coordinate := (i : Name) × Point (I i) (ZMod 2)

structure Constraint where
  kind : Kind
  position : Fin kind.arity ↪ Coordinate I

inductive AliceQuestion
  | uniform (i : Name) (p : OrderedPair (I i) (ZMod 2))
  | repair (i : Name) (p : OrderedPair (I i) (ZMod 2))
  | tested (c : Constraint I)

variable {I}

def AliceQuestion.arity : AliceQuestion I → ℕ
  | .uniform _ _ | .repair _ _ => 3
  | .tested c => c.kind.arity

def AliceQuestion.read (q : AliceQuestion I) : Fin 4 → Fin q.arity → Bit :=
  match q with
  | .uniform _ _ | .repair _ _ => evenTriple
  | .tested c => c.kind.read

def AliceQuestion.position (q : AliceQuestion I) : Fin q.arity → Coordinate I :=
  match q with
  | .uniform i p | .repair i p => fun j => ⟨i, entry p j⟩
  | .tested c => c.position

theorem entry_injective {J : Type} (p : OrderedPair J (ZMod 2)) :
    Function.Injective (entry p) := by
  have h₀ := p.property
  have h₁ : p.val.1 ≠ sumPoint p.val.1 p.val.2 p.property := by
    intro h
    have hh := congrArg Subtype.val h
    change p.val.1.val = p.val.1.val + p.val.2.val at hh
    exact p.val.2.property (add_left_cancel (show p.val.1.val + p.val.2.val =
      p.val.1.val + 0 by simpa using hh.symm))
  have h₂ : p.val.2 ≠ sumPoint p.val.1 p.val.2 p.property := by
    intro h
    have hh := congrArg Subtype.val h
    change p.val.2.val = p.val.1.val + p.val.2.val at hh
    exact p.val.1.property (add_right_cancel (show p.val.1.val + p.val.2.val =
      0 + p.val.2.val by simpa using hh.symm))
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [entry]

theorem AliceQuestion.position_injective (q : AliceQuestion I) : Function.Injective q.position := by
  cases q with
  | uniform i p | repair i p =>
    intro x y h
    have h' : HEq (entry p x) (entry p y) := (Sigma.mk.inj_iff.mp h).2
    exact entry_injective p (eq_of_heq h')
  | tested c => exact c.position.injective

open Classical in
/-- The question pair determines which bit of every Alice answer Bob must give. -/
noncomputable def projectedBit (q : AliceQuestion I) (r : Coordinate I) (a : Fin 4) : Bit :=
  if h : ∃ k, q.position k = r then q.read a (Classical.choose h) else 0

theorem projectedBit_at (q : AliceQuestion I) (k : Fin q.arity) (a : Fin 4) :
    projectedBit q (q.position k) a = q.read a k := by
  have h : ∃ t, q.position t = q.position k := ⟨k, rfl⟩
  unfold projectedBit
  rw [dite_eq_left h]
  exact congrArg (q.read a) (q.position_injective (Classical.choose_spec h))

/-- The score at a sampled slot is the same as the score of the projection predicate. -/
theorem sampled_acceptance (q : AliceQuestion I) (k : Fin q.arity) (a : Fin 4) (b : Bit) :
    projectedBit q (q.position k) a = b ↔ q.read a k = b := by rw [projectedBit_at]

end Papers.LowTotalDegree.ProjectionPCPShortVerifier
