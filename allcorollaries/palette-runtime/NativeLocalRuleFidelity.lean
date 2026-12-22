import NativeLocalRule
import SeparatorTableau

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000

/-! The native verifier evaluates exactly the separator-only local rule
on coded sites of the normalized machine. -/

namespace HaltingLCS.NativeLocalRuleFidelity

open Turing Turing.MultiTapeTM Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeTransitionLookup HaltingLCS.NativeLocalRule
open HaltingLCS.NormalizationWirePolyTime HaltingLCS.HardwiredInput HaltingLCS.MarkedReturn
open TableauTM0

def rawArrive (tab : Table) (c : NativeLocalRule.Cell) (wall : Bool) (dir : ℕ) : Head :=
  let t := lookup (tab, c.2.2, c.1)
  if c.2.1 && (!wall && decide (t.1 = dir)) then (true, t.2.1) else absent

def rawUpdate (tab : Table) (a b c : NativeLocalRule.Cell) (wl wr : Bool) : NativeLocalRule.Cell :=
  let r := lookup (tab, b.2.2, b.1)
  let l := rawArrive tab a wl 2
  if b.2.1 then
    if decide (r.1 = 0) then b else if decide (r.1 = 3) then (r.2.2, true, r.2.1) else (b.1, absent)
  else (b.1, if l.1 then l else rawArrive tab c wr 1)

def rawGuard (tab : Table) (b : NativeLocalRule.Cell) (wl wr : Bool) : Bool :=
  let r := lookup (tab, b.2.2, b.1)
  !(b.2.1 && ((decide (r.1 = 1) && wl) || (decide (r.1 = 2) && wr)))

def impl (a b : Bool) : Bool := !a || b

theorem impl_iff (a b : Bool) : impl a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

def rawVerify (tab : Table) (blank marker : SymbolCode) (a b c e : NativeLocalRule.Site) : Bool :=
  let init := if a.1 then (marker, true, (0, 0)) else (blank, absent)
  let up := rawGuard tab b.2.2 a.1 c.1 && decide (e.2.2 = rawUpdate tab a.2.2 b.2.2 c.2.2 a.1 c.1)
  let acc := b.2.2.2.1 && decide ((lookup (tab, b.2.2.2.2, b.2.2.1)).1 = 0)
  decide (b.1 = e.1) && (decide (b.2.1 = c.2.1) &&
    (impl b.1 (!c.1) && (impl b.2.1 (!e.2.1) &&
      (impl (b.2.1 && !b.1) (decide (e.2.2 = init)) &&
        (impl ((!b.1 && !b.2.1) && !e.2.1) up &&
          impl (((!b.1 && !b.2.1) && e.2.1) && a.1) acc)))))

theorem verify_eq_raw (tab : Table) (blank marker : SymbolCode) (a b c e : NativeLocalRule.Site) :
    verify ((tab, blank, marker), a, b, c, e) = rawVerify tab blank marker a b c e := rfl

theorem verify_iff (tab : Table) (blank marker : SymbolCode) (a b c e : NativeLocalRule.Site) :
    verify ((tab, blank, marker), a, b, c, e) = true ↔
      b.1 = e.1 ∧ b.2.1 = c.2.1 ∧
      (b.1 = true → c.1 = false) ∧ (b.2.1 = true → e.2.1 = false) ∧
      (b.2.1 = true → b.1 = false →
        e.2.2 = if a.1 then (marker, true, (0, 0)) else (blank, absent)) ∧
      (b.1 = false → b.2.1 = false → e.2.1 = false →
        rawGuard tab b.2.2 a.1 c.1 = true ∧
          e.2.2 = rawUpdate tab a.2.2 b.2.2 c.2.2 a.1 c.1) ∧
      (b.1 = false → b.2.1 = false → e.2.1 = true → a.1 = true →
        b.2.2.2.1 = true ∧ (lookup (tab, b.2.2.2.2, b.2.2.1)).1 = 0) := by
  simp only [verify_eq_raw, rawVerify, Bool.and_eq_true, impl_iff, Bool.not_eq_true', decide_eq_true_eq]
  tauto

section Coded

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {nq ns n : ℕ}

def headCode (eq : Λ ≃ Fin nq) : Option (Control n Λ) → Head
  | none => absent
  | some q => (true, stateCode eq q)

def cellCode (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns)
    (c : TableauTM0.Cell (Symbol Γ) (Control n Λ)) : NativeLocalRule.Cell :=
  (symbolCode es c.1, headCode eq c.2)

def siteCode (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns)
    (s : SeparatorTableau.Site (Symbol Γ) (Control n Λ)) : NativeLocalRule.Site :=
  (s.1, s.2.1, cellCode eq es s.2.2)

theorem headCode_injective (eq : Λ ≃ Fin nq) : Function.Injective (headCode (n := n) eq) := by
  intro a b h
  cases a with
  | none => cases b <;> first | rfl | cases h
  | some a =>
    cases b with
    | none => cases h
    | some b =>
      exact congrArg some (stateCode_injective eq (congrArg (fun z : Head => z.2) h))

theorem cellCode_injective (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) :
    Function.Injective (cellCode (n := n) eq es) := by
  intro a b h
  exact Prod.ext (symbolCode_injective es (congrArg (fun z : NativeLocalRule.Cell => z.1) h))
    (headCode_injective eq (congrArg (fun z : NativeLocalRule.Cell => z.2) h))

variable (M : TM0.Machine Γ Λ) (input : List Γ) (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns)

def codedTable : Table := fixedSourceWire M eq es (input.map fun t => (es t).val)
def codedEnv : Env := (codedTable M input eq es, symbolCode es default, symbolCode es leftMark)

theorem arriveExact (c : TableauTM0.Cell (Symbol Γ) (Control input.length Λ)) (wall : Bool)
    (dir : Dir) :
    rawArrive (codedTable M input eq es) (cellCode eq es c) wall
      (if dir = .left then 1 else 2) =
    headCode eq (arrival (normalize M input) dir (sentinel c wall)) := by
  obtain ⟨a, q⟩ := c
  cases wall
  · cases q with
    | none => cases dir <;> simp [rawArrive, cellCode, headCode, absent, arrival, sentinel]
    | some q =>
      have hr := lookup_exact M input eq es q a
      dsimp [rawArrive, cellCode, headCode, sentinel]
      rw [show lookup (codedTable M input eq es, stateCode eq q, symbolCode es a) = _ from hr]
      unfold rowOf
      cases hm : normalize M input q a with
      | none => cases dir <;> simp [arrival, sentinel, hm, headCode]
      | some step =>
        obtain ⟨s, z⟩ := step
        cases z with
        | move d => cases d <;> cases dir <;> simp [arrival, sentinel, hm, headCode]
        | write t => cases dir <;> simp [arrival, sentinel, hm, headCode]
  · simp [rawArrive, cellCode, headCode, absent, arrival, sentinel]

theorem guardExact (c : TableauTM0.Cell (Symbol Γ) (Control input.length Λ)) (wl wr : Bool) :
    rawGuard (codedTable M input eq es) (cellCode eq es c) wl wr =
      noExit (normalize M input) wl wr c := by
  obtain ⟨a, q⟩ := c
  cases q with
  | none => simp [rawGuard, cellCode, headCode, absent, noExit]
  | some q =>
    have hr := lookup_exact M input eq es q a
    dsimp [rawGuard, cellCode, headCode]
    rw [show lookup (codedTable M input eq es, stateCode eq q, symbolCode es a) = _ from hr]
    unfold rowOf
    cases hm : normalize M input q a with
    | none => simp [noExit, hm]
    | some step =>
      obtain ⟨s, z⟩ := step
      cases z with
      | move d => cases d <;> simp [noExit, hm]
      | write t => simp [noExit, hm]

theorem updateExact (a b c : TableauTM0.Cell (Symbol Γ) (Control input.length Λ)) (wl wr : Bool) :
    rawUpdate (codedTable M input eq es) (cellCode eq es a) (cellCode eq es b) (cellCode eq es c) wl wr =
      cellCode eq es (nextCell (normalize M input) (sentinel a wl) b (sentinel c wr)) := by
  obtain ⟨t, q⟩ := b
  cases q with
  | none =>
    have hl := arriveExact M input eq es a wl .right
    have hr := arriveExact M input eq es c wr .left
    change rawArrive _ _ _ 2 = _ at hl
    change rawArrive _ _ _ 1 = _ at hr
    change (symbolCode es t,
      if (rawArrive (codedTable M input eq es) (cellCode eq es a) wl 2).1 then
        rawArrive (codedTable M input eq es) (cellCode eq es a) wl 2
      else rawArrive (codedTable M input eq es) (cellCode eq es c) wr 1) =
        (symbolCode es t, headCode eq ((arrival (normalize M input) .right (sentinel a wl)).or
          (arrival (normalize M input) .left (sentinel c wr))))
    rw [hl, hr]
    cases arrival (normalize M input) .right (sentinel a wl) <;> rfl
  | some q =>
    have hr := lookup_exact M input eq es q t
    dsimp [rawUpdate, cellCode, headCode]
    rw [show lookup (codedTable M input eq es, stateCode eq q, symbolCode es t) = _ from hr]
    unfold rowOf
    cases hm : normalize M input q t with
    | none => simp [nextCell, hm, headCode]
    | some step =>
      obtain ⟨s, z⟩ := step
      cases z with
      | move d => cases d <;> simp [nextCell, hm, headCode]
      | write t => simp [nextCell, hm, headCode]

theorem codedAcceptExact (c : TableauTM0.Cell (Symbol Γ) (Control input.length Λ)) :
    ((cellCode eq es c).2.1 = true ∧
      (lookup (codedTable M input eq es, (cellCode eq es c).2.2, (cellCode eq es c).1)).1 = 0) ↔
    c.2.isSome = true ∧ acceptingCell (normalize M input) c = true := by
  obtain ⟨t, q⟩ := c
  cases q with
  | none => simp [cellCode, headCode, absent]
  | some q =>
    have hr := lookup_exact M input eq es q t
    simp only [cellCode, headCode, true_and, Option.isSome_some, acceptingCell]
    rw [show lookup (codedTable M input eq es, stateCode eq q, symbolCode es t) = _ from hr]
    unfold rowOf
    cases hm : normalize M input q t with
    | none => simp
    | some step =>
      obtain ⟨s, z⟩ := step
      cases z with
      | move d => cases d <;> simp
      | write t => simp

theorem verify_exact [DecidableEq Γ] [DecidableEq Λ]
    (a b c e : SeparatorTableau.Site (Symbol Γ) (Control input.length Λ)) :
    verify (codedEnv M input eq es, siteCode eq es a, siteCode eq es b, siteCode eq es c, siteCode eq es e) =
      decide (SeparatorTableau.Local (normalize M input) leftMark a b c e) := by
  rw [Bool.eq_iff_iff, verify_iff, decide_eq_true_eq]
  have hInit : (if (siteCode eq es a).1 then (symbolCode es leftMark, true, (0, 0))
      else (symbolCode es default, absent)) =
      cellCode (n := input.length) eq es (SeparatorTableau.bottomCell leftMark a.1) := by
    change (if a.1 then _ else _) = _
    cases a.1 <;> rfl
  simp only [codedEnv, hInit]
  simp only [siteCode, guardExact, updateExact, (cellCode_injective eq es).eq_iff,
    SeparatorTableau.Local, SeparatorTableau.Site.v, SeparatorTableau.Site.h, SeparatorTableau.Site.cell]
  rw [codedAcceptExact]

end Coded
end HaltingLCS.NativeLocalRuleFidelity

#print axioms HaltingLCS.NativeLocalRuleFidelity.verify_exact
