module

public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Computability.PartrecCode
import Mathlib.Tactic

/-! The exact Mathlib translation of one fixed unary universal code.
The input is the index of the varying program, never a varying machine. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.UniversalTM0Pipeline

open Turing

abbrev Program := Nat.Partrec.Code

/-- The partial recursive evaluator for the exact HALT problem used by Vidick. -/
def evaluateIndex (j : ℕ) : Part ℕ := (Denumerable.ofNat Program j).eval 0

theorem evaluateIndex_part : Partrec evaluateIndex :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat Program) (Computable.const 0)

theorem exists_universal_list_code :
    ∃ c : ToPartrec.Code, ∀ j : ℕ, (c.eval [j]).Dom ↔ (evaluateIndex j).Dom := by
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr evaluateIndex_part)
  refine ⟨c, fun j => ?_⟩
  have he := hc (⟨[j], rfl⟩ : List.Vector ℕ 1)
  change c.eval [j] = (fun x => [x]) <$> evaluateIndex j at he
  rw [he]
  rfl

def universalCode : ToPartrec.Code := exists_universal_list_code.choose

theorem universalCode_dom (p : Program) :
    (universalCode.eval [Encodable.encode p]).Dom ↔ (p.eval 0).Dom := by
  have h := exists_universal_list_code.choose_spec (Encodable.encode p)
  simpa [universalCode, evaluateIndex] using h

open PartrecToTM2

abbrev MainStack := K'.main
abbrev Store := Option Γ'
abbrev StackAlphabet : K' → Type := fun _ => Γ'
abbrev TapeAlphabet := TM2to1.Γ' K' StackAlphabet
abbrev OneLabel := TM2to1.Λ' K' StackAlphabet Λ' Store

instance : Fintype K' := Fintype.ofList [.main, .rev, .aux, .stack] (by
  intro k; cases k <;> simp)

def oneProgram : OneLabel → TM1.Stmt TapeAlphabet OneLabel Store :=
  TM2to1.tr PartrecToTM2.tr

abbrev RawLabel := TM1to0.Λ' oneProgram

@[instance_reducible]
def initialTwo (c : ToPartrec.Code) : Inhabited Λ' := ⟨trNormal c .halt⟩

@[instance_reducible]
def initialOne (c : ToPartrec.Code) : Inhabited OneLabel :=
  ⟨TM2to1.Λ'.normal (trNormal c .halt)⟩

@[instance_reducible]
def initialRaw (c : ToPartrec.Code) : Inhabited RawLabel := by
  letI := initialOne c
  exact inferInstanceAs (Inhabited (TM1to0.Λ' oneProgram))

def rawMachine (c : ToPartrec.Code) : @TM0.Machine TapeAlphabet RawLabel (initialRaw c) := by
  letI := initialOne c
  exact TM1to0.tr oneProgram

def tape (input : List ℕ) : List TapeAlphabet :=
  TM2to1.trInit (Γ := StackAlphabet) MainStack (trList input)

def rawSupports (c : ToPartrec.Code) : Finset RawLabel :=
  TM1to0.trStmts oneProgram (TM2to1.trSupp PartrecToTM2.tr (codeSupp c .halt))

theorem raw_supports (c : ToPartrec.Code) :
    @TM0.Supports TapeAlphabet RawLabel (initialRaw c)
      (rawMachine c) (rawSupports c : Set RawLabel) := by
  let : Inhabited Λ' := initialTwo c
  let : Inhabited OneLabel := initialOne c
  exact TM1to0.tr_supports oneProgram
    (TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c .halt))

set_option maxHeartbeats 1000000 in
-- Follow the checked TM2, TM1 and TM0 simulations on their exact initial tapes.
theorem raw_dom (c : ToPartrec.Code) (input : List ℕ) :
    (@TM0.eval TapeAlphabet RawLabel (initialRaw c) _ (rawMachine c) (tape input)).Dom ↔
      (c.eval input).Dom := by
  let : Inhabited Λ' := initialTwo c
  let : Inhabited OneLabel := initialOne c
  have h01 := TM1to0.tr_eval oneProgram (tape input)
  have h12 := TM2to1.tr_eval_dom PartrecToTM2.tr MainStack (trList input)
  have hi : (TM2.init MainStack (trList input) : PartrecToTM2.Cfg') =
      PartrecToTM2.init c input := by
    change TM2.Cfg.mk (some (trNormal c .halt)) none _ = TM2.Cfg.mk (some (trNormal c .halt)) none _
    congr 1
    funext k
    cases k <;> rfl
  change (@TM0.eval TapeAlphabet RawLabel (initialRaw c) _ (rawMachine c) (tape input)).Dom ↔ _
  refine (congrArg Part.Dom h01).to_iff.trans (h12.trans ?_)
  change (StateTransition.eval (TM2.step PartrecToTM2.tr)
    (TM2.init MainStack (trList input))).Dom ↔ _
  rw [hi, PartrecToTM2.tr_eval]
  rfl

theorem raw_universal (p : Program) :
    (@TM0.eval TapeAlphabet RawLabel (initialRaw universalCode) _ (rawMachine universalCode)
      (tape [Encodable.encode p])).Dom ↔ (p.eval 0).Dom :=
  (raw_dom universalCode _).trans (universalCode_dom p)

end Papers.LowTotalDegree.BCSHalting.UniversalTM0Pipeline
