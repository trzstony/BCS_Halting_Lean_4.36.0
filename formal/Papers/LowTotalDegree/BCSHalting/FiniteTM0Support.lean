module

public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic

/-! Restrict the Mathlib TM0 with genuinely finite reachable support to
a finite state type, with the same input tape and halting predicate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.FiniteTM0Support

open Turing

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ]
variable (M : TM0.Machine Γ Λ) (S : Finset Λ)
variable (hS : TM0.Supports M (S : Set Λ))

@[instance_reducible]
def supportInitial : Inhabited (↑S : Type) := ⟨⟨default, hS.1⟩⟩

local notation "stateId" => supportInitial M S hS

def project : @PointedMap Λ (↑S : Type) _ stateId := by
  letI : Inhabited (↑S : Type) := stateId
  exact ⟨fun q => if h : q ∈ S then ⟨q, h⟩ else default, by
    rw [dite_eq_left (show (default : Λ) ∈ S from hS.1)]
    rfl⟩

omit [Inhabited Γ] in
theorem project_val (q : Λ) (hq : q ∈ S) :
    ((project M S hS) q).val = q := by
  simp only [project, PointedMap.mk_val, dite_eq_left hq]

def idTape : PointedMap Γ Γ := ⟨id, rfl⟩

def restrict : @TM0.Machine Γ (↑S : Type) stateId := by
  letI : Inhabited (↑S : Type) := stateId
  exact M.map (idTape : PointedMap Γ Γ) idTape (project M S hS) Subtype.val

set_option maxHeartbeats 600000 in
-- The finite restriction reuses Mathlib's exact step simulation.
theorem restrict_dom (input : List Γ) :
    (@TM0.eval Γ (↑S : Type) stateId _ (restrict M S hS) input).Dom ↔
      (TM0.eval M input).Dom := by
  let : Inhabited (↑S : Type) := stateId
  let g := project M S hS
  have hR := TM0.Machine.map_respects M (idTape : PointedMap Γ Γ) idTape g Subtype.val hS
    (fun _ => rfl) (project_val M S hS)
  have hI : (TM0.init input : TM0.Cfg Γ Λ).q ∈ (S : Set Λ) ∧
      TM0.Cfg.map (idTape : PointedMap Γ Γ) g (TM0.init input) = TM0.init input := by
    refine ⟨hS.1, ?_⟩
    rw [TM0.map_init]
    simp only [idTape, PointedMap.mk_val, List.map_id]
  exact StateTransition.tr_eval_dom hR hI

end Papers.LowTotalDegree.BCSHalting.FiniteTM0Support
