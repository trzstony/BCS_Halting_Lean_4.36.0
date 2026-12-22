import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeFreshRegister

variable {d T E : Type*} [Fintype d] [DecidableEq d] [Fintype T] [DecidableEq T]
    [Fintype E] [DecidableEq E] {a : ℕ}

abbrev ReadoutMemory (d T E : Type*) (a : ℕ) := d × (T → Fin a × E)
abbrev NonReadout (d T E : Type*) (a : ℕ) (t : T) :=
  d × E × ({s : T // s ≠ t} → Fin a × E)

/-- Pull out only the public answer at the fixed register, leaving all private
Kraus labels and previous records in the other coordinates. -/
def splitReadout (t : T) :
    ReadoutMemory d T E a ≃ NonReadout d T E a t × Fin a where
  toFun v := ((v.1,(v.2 t).2,fun s => v.2 s), (v.2 t).1)
  invFun v := (v.1.1,fun s => if h : s = t then (v.2,v.1.2.1) else v.1.2.2 ⟨s,h⟩)
  left_inv v := by
    apply Prod.ext
    · rfl
    · funext s
      by_cases hs : s = t
      · subst s; simp
      · simp [hs]
  right_inv v := by
    rcases v with ⟨⟨x,e,f⟩,b⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · simp
        · funext s
          simp [s.property]
    · simp

/-- Dense local coordinate encoding, with the visible answer as residue. -/
noncomputable def packReadout (t : T) : ReadoutMemory d T E a ≃
    Fin (Fintype.card (NonReadout d T E a t) * a) :=
  (splitReadout t).trans
    (((Fintype.equivFin (NonReadout d T E a t)).prodCongr (Equiv.refl (Fin a))).trans finProdFinEquiv)

theorem packReadout_answer (t : T) (v : ReadoutMemory d T E a) :
    (packReadout t v).val % a = (v.2 t).1.val := by
  change ((v.2 t).1.val + a * ((Fintype.equivFin (NonReadout d T E a t)) (splitReadout t v).1).val) % a = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (v.2 t).1.isLt]

/-- Swap the chosen fresh register with the fixed answer register. It is an
involutory local coordinate permutation; the private registers are retained. -/
def readoutSwap (fixed fresh : T) : ReadoutMemory d T E a ≃ ReadoutMemory d T E a where
  toFun v := (v.1,fun s => v.2 (Equiv.swap fixed fresh s))
  invFun v := (v.1,fun s => v.2 (Equiv.swap fixed fresh s))
  left_inv v := by
    apply Prod.ext
    · rfl
    · funext s; simp
  right_inv v := by
    apply Prod.ext
    · rfl
    · funext s; simp

theorem readoutSwap_answer (fixed fresh : T) (v : ReadoutMemory d T E a) :
    ((readoutSwap fixed fresh v).2 fixed).1 = (v.2 fresh).1 := by
  simp [readoutSwap]

theorem packedSwap_answer (fixed fresh : T) (v : ReadoutMemory d T E a) :
    (packReadout fixed (readoutSwap fixed fresh v)).val % a = (v.2 fresh).1.val := by
  rw [packReadout_answer,readoutSwap_answer]

end HaltingLCS.NativeFreshRegister
#print axioms HaltingLCS.NativeFreshRegister.packedSwap_answer
