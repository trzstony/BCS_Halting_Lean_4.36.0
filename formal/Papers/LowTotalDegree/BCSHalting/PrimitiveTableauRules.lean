module

public import Papers.LowTotalDegree.BCSHalting.PrimitiveTableauPhase
public import Papers.LowTotalDegree.BCSHalting.PrimitiveTableauAlphabet
import Mathlib.Tactic

/-! Split the actual raw tableau rule into a fixed finite check, and the
primitive recursive input cursor check. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveTableauRules

open Primrec Turing TableauTM0 TableauPeriodicRules PrimitiveTableauAlphabet
open Cslib.WangTile.Robinson (Index tile components)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]

namespace RowData
def v (s : Prefix Γ Λ) : Bool := s.1
def h (s : Prefix Γ Λ) : Bool := s.2.1
def east (s : Prefix Γ Λ) : Bool := s.2.2.1
def north (s : Prefix Γ Λ) : Bool := s.2.2.2.1
def index (s : Prefix Γ Λ) : Index := s.2.2.2.2.1
def cell (s : Prefix Γ Λ) : Cell Γ Λ := s.2.2.2.2.2
end RowData

abbrev Window (T : Type) := (T × T × T) × (T × T × T)

/-- The input-independent portion of the tableau rule. -/
def Fixed (M : TM0.Machine Γ Λ) (a b c e f : Prefix Γ Λ) : Prop :=
  RowData.v b = RowData.v e ∧ RowData.h b = RowData.h c ∧
  (RowData.v b = true → RowData.v c = false) ∧
  (RowData.h b = true → RowData.h e = false) ∧
  (RowData.v b = true → RowData.h b = false → RowData.east f = true) ∧
  (RowData.east b = true → RowData.h b = false → RowData.v b = false ∧ RowData.east f = true) ∧
  (RowData.h b = true → RowData.v b = false → RowData.north f = true) ∧
  (RowData.north b = true → RowData.v b = false → RowData.h b = false ∧ RowData.north f = true) ∧
  (RowData.v b = false → RowData.v c = false → RowData.h b = false →
    (tile (components (RowData.index b))).right = (tile (components (RowData.index c))).left) ∧
  (RowData.v b = false → RowData.h b = false → RowData.h e = false →
    (tile (components (RowData.index b))).top = (tile (components (RowData.index e))).bottom) ∧
  (RowData.v b = false → RowData.h b = false → RowData.h e = false →
    noExit M (RowData.v a) (RowData.v c) (RowData.cell b) = true ∧
      RowData.cell e = nextCell M (sentinel (RowData.cell a) (RowData.v a)) (RowData.cell b)
        (sentinel (RowData.cell c) (RowData.v c))) ∧
  (RowData.v b = false → RowData.h b = false → RowData.h e = true →
    acceptingCell M (RowData.cell b) = true)

set_option synthInstance.maxSize 1024 in
instance (M : TM0.Machine Γ Λ) (a b c e f : Prefix Γ Λ) : Decidable (Fixed M a b c e f) := by
  unfold Fixed
  infer_instance

def fixedOk (M : TM0.Machine Γ Λ) (p : Window (Prefix Γ Λ)) : Bool :=
  decide (Fixed M p.1.1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2)

def strip (p : Window (Raw Γ Λ)) : Window (Prefix Γ Λ) :=
  ((p.1.1.1, p.1.2.1.1, p.1.2.2.1), (p.2.1.1, p.2.2.1.1, p.2.2.2.1))

def bottomOk (input : List Γ) (b d e f : Raw Γ Λ) : Bool :=
  if RowData.h b.1 && !RowData.v e.1 then
    (!RowData.v d.1 || e.2.isNone) &&
      decide (PrimitiveTableauPhase.step default default input e.2 (RowData.cell e.1) =
        some f.2) &&
      (!RowData.v f.1 || decide (f.2 = some input.length))
  else true

def rawOk (M : TM0.Machine Γ Λ) (input : List Γ) (p : Window (Raw Γ Λ)) : Bool :=
  fixedOk M (strip p) && bottomOk input p.1.2.1 p.2.1 p.2.2.1 p.2.2.2

theorem bottomOk_exact (input : List Γ) (b d e f : Site Γ Λ input.length) :
    bottomOk input (rawOf b) (rawOf d) (rawOf e) (rawOf f) = true ↔
      (b.h = true → e.v = false →
        (d.v = true → e.phase = none) ∧
          TableauBottomScan.step default default input e.phase e.cell = some f.phase ∧
          (f.v = true → f.phase = some (Fin.last input.length))) := by
  have hi : Function.Injective (Option.map (Option.map (Fin.val : Fin (input.length + 1) → ℕ))) :=
    Option.map_injective (Option.map_injective Fin.val_injective)
  have hi₁ : Function.Injective (Option.map (Fin.val : Fin (input.length + 1) → ℕ)) :=
    Option.map_injective Fin.val_injective
  unfold bottomOk
  simp only [rawOf, RowData.v, RowData.h, RowData.cell]
  have h₁ : (Option.map Fin.val e.phase).isNone = true ↔ e.phase = none := by
    cases e.phase <;> simp
  have h₂ : PrimitiveTableauPhase.step default default input (e.phase.map Fin.val) e.cell =
      some (Option.map Fin.val f.phase) ↔
      TableauBottomScan.step default default input e.phase e.cell = some f.phase := by
    rw [PrimitiveTableauPhase.step_exact]
    change _ = Option.map (Option.map Fin.val) (some f.phase) ↔ _
    exact hi.eq_iff
  have h₃ : Option.map Fin.val f.phase = some input.length ↔
      f.phase = some (Fin.last input.length) := by
    change _ = Option.map Fin.val (some (Fin.last input.length)) ↔ _
    exact hi₁.eq_iff
  simp only [Bool.ite_eq_true_distrib, Bool.and_eq_true, Bool.or_eq_true_iff,
    Bool.not_eq_true_eq_eq_false, decide_eq_true_eq, h₁, h₂, h₃]
  by_cases hb : b.h = true <;> by_cases he : e.v = true <;>
    by_cases hd : d.v = true <;> by_cases hf : f.v = true <;>
    simp_all [and_assoc]

theorem rawOk_exact (M : TM0.Machine Γ Λ) (input : List Γ)
    (a b c d e f : Site Γ Λ input.length) :
    rawOk M input ((rawOf a, rawOf b, rawOf c), (rawOf d, rawOf e, rawOf f)) = true ↔
      Local M input a b c d e f := by
  rw [rawOk, Bool.and_eq_true]
  change (fixedOk M (strip ((rawOf a, rawOf b, rawOf c), (rawOf d, rawOf e, rawOf f))) = true ∧
    bottomOk input (rawOf b) (rawOf d) (rawOf e) (rawOf f) = true) ↔ _
  rw [bottomOk_exact, fixedOk, decide_eq_true_eq]
  unfold strip rawOf Fixed Local
  dsimp only [RowData.v, RowData.h, RowData.east, RowData.north, RowData.index, RowData.cell]
  tauto

variable [Primcodable Γ] [Primcodable Λ]

omit [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ] in
theorem strip_rec : Primrec (strip (Γ := Γ) (Λ := Λ)) := by
  have h : Primrec fun r : Raw Γ Λ × Raw Γ Λ × Raw Γ Λ =>
      (r.1.1, r.2.1.1, r.2.2.1) :=
    (fst.comp fst).pair ((fst.comp (fst.comp snd)).pair (fst.comp (snd.comp snd)))
  exact (h.comp fst).pair (h.comp snd)

theorem fixedOk_rec [Finite Γ] [Finite Λ] (M : TM0.Machine Γ Λ) : Primrec (fixedOk M) :=
  dom_finite _

abbrev BottomInput (Γ Λ : Type) :=
  List Γ × Raw Γ Λ × Raw Γ Λ × Raw Γ Λ × Raw Γ Λ

theorem bottomOk_rec : Primrec fun z : BottomInput Γ Λ =>
    bottomOk z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have hb : Primrec fun z : BottomInput Γ Λ => z.2.1 := fst.comp snd
  have hd : Primrec fun z : BottomInput Γ Λ => z.2.2.1 := fst.comp (snd.comp snd)
  have he : Primrec fun z : BottomInput Γ Λ => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hf : Primrec fun z : BottomInput Γ Λ => z.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hV : Primrec fun a : Raw Γ Λ => RowData.v a.1 := fst.comp fst
  have hH : Primrec fun a : Raw Γ Λ => RowData.h a.1 := fst.comp (snd.comp fst)
  have hCell : Primrec fun a : Raw Γ Λ => RowData.cell a.1 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have hstep : Primrec fun z : BottomInput Γ Λ =>
      PrimitiveTableauPhase.step default default z.1 z.2.2.2.1.2 (RowData.cell z.2.2.2.1.1) :=
    (PrimitiveTableauPhase.step_rec default default).comp
      (fst.pair ((snd.comp he).pair (hCell.comp he)))
  have h₀ := Primrec.or.comp (Primrec.not.comp (hV.comp hd))
    (Primrec.not.comp (option_isSome.comp (snd.comp he)))
  have h₁ := (Primrec.eq.comp hstep (option_some.comp (snd.comp hf))).decide
  have h₂ := Primrec.or.comp (Primrec.not.comp (hV.comp hf))
    ((Primrec.eq.comp (snd.comp hf) (option_some.comp (list_length.comp fst))).decide)
  have h := Primrec.cond (Primrec.and.comp (hH.comp hb) (Primrec.not.comp (hV.comp he)))
    (Primrec.and.comp (Primrec.and.comp h₀ h₁) h₂) (const true)
  refine h.of_eq fun z => ?_
  simp [bottomOk, Bool.cond_eq_ite]

theorem rawOk_rec [Finite Γ] [Finite Λ] (M : TM0.Machine Γ Λ) : Primrec₂ (rawOk M) := by
  let E := List Γ × Window (Raw Γ Λ)
  have hb : Primrec fun z : E => z.2.1.2.1 := fst.comp (snd.comp (fst.comp snd))
  have hd : Primrec fun z : E => z.2.2.1 := fst.comp (snd.comp snd)
  have he : Primrec fun z : E => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hf : Primrec fun z : E => z.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  exact Primrec.and.comp ((fixedOk_rec M).comp (strip_rec.comp snd))
    (bottomOk_rec.comp (fst.pair (hb.pair (hd.pair (he.pair hf)))))

end Papers.LowTotalDegree.BCSHalting.PrimitiveTableauRules
