module

public import Papers.LowTotalDegree.BCSHalting.TableauBottomScan
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Replace the input-length-indexed bottom-row cursor with a primitive
natural wire code, preserving the exact scanner relation. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveTableauPhase

open Primrec

variable {A Q : Type} [DecidableEq A] [DecidableEq Q]

def cursor (blank : A) (input : List A) (j : ℕ) (a : A) : Option ℕ :=
  match input[j]? with
  | some b => if a = b then some (j + 1) else none
  | none => if a = blank then some j else none

def step (blank : A) (start : Q) (input : List A) (p : Option ℕ) (c : A × Option Q) :
    Option (Option ℕ) :=
  if c.2.isSome then
    if p.isNone && decide (c.2 = some start) then (cursor blank input 0 c.1).map some else none
  else if p.isSome then (cursor blank input (p.getD 0) c.1).map some
  else if c.1 = blank then some none else none

theorem cursor_exact (blank : A) (input : List A) (p : Fin (input.length + 1)) (a : A) :
    cursor blank input p.val a = (TableauRowScans.cursorStep blank input p a).map Fin.val := by
  unfold cursor TableauRowScans.cursorStep
  by_cases hp : p.val < input.length
  · rw [List.getElem?_eq_getElem hp, dite_eq_left hp]
    by_cases ha : a = input[p.val] <;> simp [ha]
  · rw [List.getElem?_eq_none (by omega), dite_eq_right hp]
    by_cases ha : a = blank <;> simp [ha]

theorem step_exact (blank : A) (start : Q) (input : List A)
    (p : Option (Fin (input.length + 1))) (c : A × Option Q) :
    step blank start input (p.map Fin.val) c =
      (TableauBottomScan.step blank start input p c).map (Option.map Fin.val) := by
  rcases c with ⟨a, q⟩
  cases p <;> cases q <;> simp [step, TableauBottomScan.step, cursor_exact]
  split
  · simpa only [Fin.val_zero, Option.map_map, Function.comp_def, Option.map_some] using
      congrArg (Option.map some) (cursor_exact blank input (0 : Fin (input.length + 1)) a)
  · rfl

variable [Primcodable A] [Primcodable Q]

theorem cursor_rec (blank : A) :
    Primrec fun z : List A × ℕ × A => cursor blank z.1 z.2.1 z.2.2 := by
  have h₀ : Primrec fun z : List A × ℕ × A => if z.2.2 = blank then some z.2.1 else none :=
    Primrec.ite (Primrec.eq.comp (snd.comp snd) (const blank))
      (option_some.comp (fst.comp snd)) (const none)
  have h₁ : Primrec₂ fun z : List A × ℕ × A => fun b : A =>
      if z.2.2 = b then some (z.2.1 + 1) else none :=
    to₂ <| Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) snd)
      (option_some.comp (succ.comp (fst.comp (snd.comp fst)))) (const none)
  refine (option_casesOn (list_getElem?.comp fst (fst.comp snd)) h₀ h₁).of_eq fun z => ?_
  unfold cursor
  cases z.1[z.2.1]? <;> rfl

theorem step_rec (blank : A) (start : Q) :
    Primrec fun z : List A × Option ℕ × (A × Option Q) => step blank start z.1 z.2.1 z.2.2 := by
  let B := List A × Option ℕ × (A × Option Q)
  have ha : Primrec fun z : B => z.2.2.1 := fst.comp (snd.comp snd)
  have hq : Primrec fun z : B => z.2.2.2 := snd.comp (snd.comp snd)
  have hp : Primrec fun z : B => z.2.1 := fst.comp snd
  have hi : Primrec fun z : B => z.1 := fst
  have hNo : Primrec fun z : B => z.2.1.isNone := by
    exact (Primrec.not.comp (option_isSome.comp hp)).of_eq fun z => by cases z.2.1 <;> rfl
  have hEq : Primrec fun z : B => decide (z.2.2.2 = some start) :=
    (Primrec.eq.comp hq (const (some start))).decide
  have hC₀ : Primrec fun z : B => cursor blank z.1 0 z.2.2.1 :=
    (cursor_rec blank).comp (hi.pair ((const 0).pair ha))
  have hC₁ : Primrec fun z : B => cursor blank z.1 (z.2.1.getD 0) z.2.2.1 :=
    (cursor_rec blank).comp (hi.pair ((option_getD.comp hp (const 0)).pair ha))
  have hSome : Primrec₂ fun (_ : B) (j : ℕ) => (some j : Option ℕ) :=
    (option_some.comp snd).to₂
  have h₀ := option_map hC₀ hSome
  have h₁ := option_map hC₁ hSome
  have h₂ := Primrec.ite (Primrec.eq.comp ha (const blank)) (const (some none : Option (Option ℕ)))
    (const none)
  have hx := Primrec.cond (Primrec.and.comp hNo hEq) h₀ (const none)
  have hy := Primrec.cond (option_isSome.comp hp) h₁ h₂
  simpa only [step, Bool.cond_eq_ite] using Primrec.cond (option_isSome.comp hq) hx hy

end Papers.LowTotalDegree.BCSHalting.PrimitiveTableauPhase
