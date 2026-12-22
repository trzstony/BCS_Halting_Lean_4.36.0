module

public import Papers.LowTotalDegree.BCSHalting.TableauBottomTM0
public import Papers.LowTotalDegree.BCSHalting.PeriodicGridScaffold
public import Papers.LowTotalDegree.BCSHalting.WangPatchCompiler
public import Mathlib.Logic.Equiv.Finset

/-! A finite, executable (3\times2) patch rule for all three layers:
a seam - marked Robinson scaffold, diagonal crossing signals, and the
exact TM0 computation with a bottom - row input scan. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TableauPeriodicRules

open Turing TableauTM0 TableauBottomScan
open Cslib.WangTile.Robinson (Index tile components)

abbrev Site (Γ Λ : Type) (n : ℕ) :=
  Bool × Bool × Bool × Bool × Index × Cell Γ Λ × Option (Fin (n + 1))

namespace Site

variable {Γ Λ : Type} {n : ℕ}

def v (s : Site Γ Λ n) : Bool := s.1
def h (s : Site Γ Λ n) : Bool := s.2.1
def east (s : Site Γ Λ n) : Bool := s.2.2.1
def north (s : Site Γ Λ n) : Bool := s.2.2.2.1
def index (s : Site Γ Λ n) : Index := s.2.2.2.2.1
def cell (s : Site Γ Λ n) : Cell Γ Λ := s.2.2.2.2.2.1
def phase (s : Site Γ Λ n) : Option (Fin (n + 1)) := s.2.2.2.2.2.2

end Site

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]

/-- The rule is centered at b in the lower row and e in the upper row.
Robinson edge colors are unconstrained across seams. Bottom phases are
attached to the edge before each cell; at the right seam the scan ends. -/
def Local (M : TM0.Machine Γ Λ) (input : List Γ)
    (a b c d e f : Site Γ Λ input.length) : Prop :=
  b.v = e.v ∧ b.h = c.h ∧
  (b.v = true → c.v = false) ∧ (b.h = true → e.h = false) ∧
  (b.v = true → b.h = false → f.east = true) ∧
  (b.east = true → b.h = false → b.v = false ∧ f.east = true) ∧
  (b.h = true → b.v = false → f.north = true) ∧
  (b.north = true → b.v = false → b.h = false ∧ f.north = true) ∧
  (b.v = false → c.v = false → b.h = false →
    (tile (components b.index)).right = (tile (components c.index)).left) ∧
  (b.v = false → b.h = false → e.h = false →
    (tile (components b.index)).top = (tile (components e.index)).bottom) ∧
  (b.v = false → b.h = false → e.h = false →
    noExit M a.v c.v b.cell = true ∧
      e.cell = nextCell M (sentinel a.cell a.v) b.cell (sentinel c.cell c.v)) ∧
  (b.v = false → b.h = false → e.h = true → acceptingCell M b.cell = true) ∧
  (b.h = true → e.v = false →
    (d.v = true → e.phase = none) ∧
      step (default : Γ) (default : Λ) input e.phase e.cell = some f.phase ∧
      (f.v = true → f.phase = some (Fin.last input.length)))

set_option synthInstance.maxSize 1024 in
instance (M : TM0.Machine Γ Λ) (input : List Γ) (a b c d e f : Site Γ Λ input.length) :
    Decidable (Local M input a b c d e f) := by
  unfold Local
  infer_instance

def At (M : TM0.Machine Γ Λ) (input : List Γ) (s : ℤ → ℤ → Site Γ Λ input.length)
    (x y : ℤ) : Prop :=
  Local M input (s (x - 1) y) (s x y) (s (x + 1) y)
    (s (x - 1) (y + 1)) (s x (y + 1)) (s (x + 1) (y + 1))

def AxisPeriodic (M : TM0.Machine Γ Λ) (input : List Γ) : Prop :=
  ∃ (s : ℤ → ℤ → Site Γ Λ input.length) (m n : ℕ), 0 < m ∧ 0 < n ∧
    (∀ x y, s (x + m) y = s x y) ∧ (∀ x y, s x (y + n) = s x y) ∧
    ∀ x y, At M input s x y

section Compile

variable [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

def labels (input : List Γ) : Site Γ Λ input.length ≃
    Fin (Fintype.card (Site Γ Λ input.length)) :=
  Encodable.fintypeEquivFin

def ok (M : TM0.Machine Γ Λ) (input : List Γ)
    (w : WangPatchCompiler.Patch (Fintype.card (Site Γ Λ input.length))) : Bool :=
  let g := (labels (Γ := Γ) (Λ := Λ) input).symm
  decide (Local M input (g w.1.1) (g w.1.2.1) (g w.1.2.2)
    (g w.2.1) (g w.2.2.1) (g w.2.2.2))

def compile (M : TM0.Machine Γ Λ) (input : List Γ) : Wang.TileSet :=
  WangPatchCompiler.compile (ok M input)

theorem ok_at (M : TM0.Machine Γ Λ) (input : List Γ)
    (s : ℤ → ℤ → Site Γ Λ input.length) (x y : ℤ) :
    ok M input (WangPatchCompiler.patchAt
      (fun a b => labels (Γ := Γ) (Λ := Λ) input (s a b)) (x - 1) y) = true ↔
      At M input s x y := by
  simp only [ok, WangPatchCompiler.patchAt, At, Equiv.symm_apply_apply, decide_eq_true_eq,
    sub_add_cancel, show x - 1 + 2 = x + 1 by omega]

theorem compile_iff (M : TM0.Machine Γ Λ) (input : List Γ) :
    Wang.HasDoublyPeriodicTiling (compile M input) ↔ AxisPeriodic M input := by
  rw [compile, WangPatchCompiler.compile_correct]
  let e := labels (Γ := Γ) (Λ := Λ) input
  constructor
  · rintro ⟨s, m, n, hm, hn, hx, hy, hs⟩
    refine ⟨fun x y => e.symm (s x y), m, n, hm, hn,
      fun x y => congrArg e.symm (hx x y), fun x y => congrArg e.symm (hy x y), ?_⟩
    intro x y
    apply (ok_at M input (fun a b => e.symm (s a b)) x y).mp
    simpa only [e, Equiv.apply_symm_apply] using hs (x - 1) y
  · rintro ⟨s, m, n, hm, hn, hx, hy, hs⟩
    refine ⟨fun x y => e (s x y), m, n, hm, hn,
      fun x y => congrArg e (hx x y), fun x y => congrArg e (hy x y), ?_⟩
    intro x y
    have h := (ok_at M input s (x + 1) y).mpr (hs (x + 1) y)
    simpa only [add_sub_cancel_right] using h

end Compile
end Papers.LowTotalDegree.BCSHalting.TableauPeriodicRules
