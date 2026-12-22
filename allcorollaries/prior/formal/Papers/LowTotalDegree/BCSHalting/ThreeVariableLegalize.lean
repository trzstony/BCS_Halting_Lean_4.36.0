module

public import Papers.LowTotalDegree.BCSHalting.ThreeVariableRows
public import Papers.LowTotalDegree.BCSHalting.ComparisonBitReadout
public import Papers.LowTotalDegree.BCSHalting.TraceVectorFourier

/-! Question-local legalization of a three-bit row answer. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

/-- Only the third bit is repaired, using the right-hand side visible to Alice. -/
def repairThreeAnswer (rhs : Bool) (a : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (decodeThreeAnswer rhs (a.1, a.2.1)).val

theorem repairThreeAnswer_legal (rhs : Bool) (a : Bool × Bool × Bool) :
    parity3 (repairThreeAnswer rhs a) = rhs :=
  (decodeThreeAnswer rhs (a.1, a.2.1)).property

theorem repairThreeAnswer_eq_of_legal {rhs : Bool} {a : Bool × Bool × Bool}
    (h : parity3 a = rhs) : repairThreeAnswer rhs a = a := by
  exact congrArg Subtype.val (decode_encodeThreeAnswer rhs ⟨a, h⟩)

theorem signBit_parity3 (a : Bool × Bool × Bool) :
    ProjectiveLegalRows.signBit (responseAtSlot a 0) *
      ProjectiveLegalRows.signBit (responseAtSlot a 1) *
      ProjectiveLegalRows.signBit (responseAtSlot a 2) =
      ProjectiveLegalRows.signBit (parity3 a) := by
  rcases a with ⟨u, v, w⟩
  cases u <;> cases v <;> cases w <;>
    norm_num [ProjectiveLegalRows.signBit, responseAtSlot, parity3, Bool.xor]

/-- If the source verifier only accepts legal answers, the repaired answer
still accepts on every originally accepting edge. -/
theorem repairThreeAnswer_preserves_acceptance {B : Type*}
    (rhs : Bool) (accept : (Bool × Bool × Bool) → B → Bool)
    (h : ∀ a b, accept a b = true → parity3 a = rhs)
    (a : Bool × Bool × Bool) (b : B) (ha : accept a b = true) :
    accept (repairThreeAnswer rhs a) b = true := by
  rwa [repairThreeAnswer_eq_of_legal (h a b ha)]


/-- The parity text carried by a comparison question, expressed as a Boolean. -/
noncomputable def comparisonRhs {F I : Type} [Field F] [Algebra (ZMod 2) F]
    [Fintype I] (c s : I → F) : Bool :=
  decide (Algebra.trace (ZMod 2) F (c ⬝ᵥ s) ≠ 0)

theorem signBit_comparisonRhs {F I : Type} [Field F] [Algebra (ZMod 2) F]
    [Fintype I] (c s : I → F) :
    ProjectiveLegalRows.signBit (comparisonRhs c s) = TraceCharacter.vectorSign c s := by
  rw [TraceCharacter.vectorSign_dotProduct]
  by_cases h : Algebra.trace (ZMod 2) F (c ⬝ᵥ s) = 0 <;>
    simp [comparisonRhs, ProjectiveLegalRows.signBit, TraceCharacter.bitSign, h]

end Papers.LowTotalDegree.BCSHalting
