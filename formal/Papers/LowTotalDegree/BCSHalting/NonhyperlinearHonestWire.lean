module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearIncidenceModel
public import Papers.LowTotalDegree.BCSHalting.UniversalComputableVerifierEndpoint
import Mathlib.Tactic

/-! Carry the concrete honest affine incidence witnesses through the exact
rational row, slope-name permutation and zero-filtered numeric serializer. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearHonestWire

open QuantumParallelRepetition ThreeVariableVerifierCore VerifierPerfectIncidence
open ConcreteVerifierPerfect NumericWireCode VerifierWireFormat
open RationalComparisonRows SerializedRevisedVerifier VerifierSlopeRenaming
open Encodable
open scoped ComplexOrder MatrixOrder

variable {V : Type} [Encodable V] {m : ℕ}

def defaultBit (m : ℕ) : POVM Bool (Fin m) where
  effect b := if b then 0 else 1
  positive b := by
    cases b
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  complete := by simp

def numericPOVM (Q : V → POVM Bool (Fin m)) (n : ℕ) : POVM Bool (Fin m) :=
  match Encodable.decode (α := V) n with
  | some v => Q v
  | none => defaultBit m

theorem numericPOVM_encode (Q : V → POVM Bool (Fin m)) (v : V) :
    numericPOVM Q (Encodable.encode v) = Q v := by
  simp [numericPOVM]

theorem numeric_hasRow (Q : V → POVM Bool (Fin m)) (e : Equation V)
    (h : HasRow Q e) : HasRow (numericPOVM Q) ((fun i => Encodable.encode (e.1 i)), e.2) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P, ?_⟩
  intro i a b hab
  rw [show numericPOVM Q (Encodable.encode (e.1 i)) = Q (e.1 i) from numericPOVM_encode Q _]
  exact hP i a b hab

section Serializer

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] [Fintype X] [Fintype Y] [Encodable X] [Encodable Y]
  {k q b : ℕ} {D : AffineGameReuse.Data X Y k}

omit [Encodable X] [Encodable Y] in
private theorem audited_hasRow (P : AffineProjectors D m)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (a : AuditedIndex (F := F) (b := b) D) (ha : 0 < (audited D hb hk).mass a) :
    HasRow (variablePOVM P) ((audited D hb hk).row a) := by
  rcases a with i | j | j
  · apply comparison_hasRow P hb
    exact pos_of_mul_pos_right ha (by norm_num)
  · exact left_hasRow P j
  · exact right_hasRow P hk j

set_option synthInstance.maxSize 800 in
-- The types are the literal rational serializer index and named equation.
theorem serialize_hasRows (e : F ≃ Fin q) (T : TraceTable F) (P : AffineProjectors D m)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) :
    ∃ Q : ℕ → POVM Bool (Fin m), ∀ r,
      r ∈ PositiveVerifierWire.support (ExecutableVerifierRows.serialize e T D hb hk) →
        HasRow Q (r.atSlot, r.rhs) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let A := code e T D hb hk
  let Q₀ := fun v => variablePOVM P (varPerm e D v)
  refine ⟨numericPOVM Q₀, ?_⟩
  intro r hr
  obtain ⟨hi, hPos⟩ := List.mem_filter.mp hr
  change r ∈ VerifierWireFormat.serialize A at hi
  obtain ⟨j, rfl⟩ := (mem_serialize A r).mp hi
  have hM : (0 : ℝ) < (audited D hb hk).mass (indexEquiv e D (j, 0)) := by
    rw [← mass_eq e T D hb hk]
    change (0 : ℝ) < ((A.mass j / 3 : ℚ) : ℝ)
    have hp : 0 < A.mass j := of_decide_eq_true hPos
    exact_mod_cast div_pos hp (show (0 : ℚ) < 3 by norm_num)
  have hR := audited_hasRow P hb hk _ hM
  rw [← row_eq e T D hb hk (j, 0)] at hR
  have hQ : HasRow Q₀ (A.row j) := hR
  have hE : ((encodeRow A j).atSlot, (encodeRow A j).rhs) =
      ((fun i => Encodable.encode ((A.row j).1 i)), (A.row j).2) := by
    exact Prod.ext (funext (encodeRow_slot A j)) rfl
  rw [hE]
  exact numeric_hasRow Q₀ (A.row j) hQ

end Serializer

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearHonestWire
