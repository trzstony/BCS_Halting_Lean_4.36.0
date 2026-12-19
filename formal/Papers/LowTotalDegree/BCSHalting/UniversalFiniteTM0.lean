module

public import Papers.LowTotalDegree.BCSHalting.UniversalTM0TapeComputability
import Mathlib.Tactic

/-! One fixed, genuinely finite Mathlib TM0 for the exact Vidick HALT
predicate, with a total computable input tape encoder. This is the
machine to which a single fixed-machine cutoff can be applied. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.UniversalFiniteTM0

open Turing UniversalTM0Pipeline UniversalTM0TapeComputability

abbrev Alphabet := TapeAlphabet
abbrev Label := (↑(rawSupports universalCode) : Type)

instance : Inhabited Label :=
  ⟨⟨(initialRaw universalCode).default, (raw_supports universalCode).1⟩⟩

instance : DecidableEq Label := Classical.decEq _

instance : DecidableEq Alphabet := Classical.decEq _

instance : Primcodable Label :=
  Primcodable.ofEquiv (Fin (Fintype.card Label)) (Fintype.equivFin Label)

def machine : TM0.Machine Alphabet Label := by
  letI : Inhabited RawLabel := initialRaw universalCode
  letI : DecidableEq RawLabel := Classical.decEq _
  exact FiniteTM0Support.restrict (rawMachine universalCode) (rawSupports universalCode)
    (raw_supports universalCode)

theorem machine_dom (p : Program) :
    (TM0.eval machine (programTape p)).Dom ↔ (p.eval 0).Dom := by
  let : Inhabited RawLabel := initialRaw universalCode
  let : DecidableEq RawLabel := Classical.decEq _
  have h := FiniteTM0Support.restrict_dom (rawMachine universalCode) (rawSupports universalCode)
    (raw_supports universalCode) (programTape p)
  exact h.trans (raw_universal p)

/-- There is no nonuniform program-to-machine choice: the only varying
object in the precise equivalence is the computable tape. -/
theorem exact_halting_encoder :
    Computable programTape ∧
      ∀ p : Program, (TM0.eval machine (programTape p)).Dom ↔ (p.eval 0).Dom :=
  ⟨programTape_computable, machine_dom⟩

end Papers.LowTotalDegree.BCSHalting.UniversalFiniteTM0
