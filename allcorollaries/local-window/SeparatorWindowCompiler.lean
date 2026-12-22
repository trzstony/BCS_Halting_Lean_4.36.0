import MarkedWindowCompiler
import SeparatorTableau

/-! Apply the checked centered-window compiler to the actual separator-only rule
on the marked-blank tape. Machine normalization itself is a separate input. -/

namespace HaltingLCS.SeparatorWindowCompiler

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DesignatedCorner HaltingLCS.MarkedWindowCompiler HaltingLCS.SeparatorTableau
open Turing

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

def labels (Γ Λ : Type) [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ] :
    Site Γ Λ ≃ Fin (Fintype.card (Site Γ Λ)) := Encodable.fintypeEquivFin

theorem alphabet_size (Γ Λ : Type) [Fintype Γ] [Fintype Λ] :
    Fintype.card (Site Γ Λ) = 4 * Fintype.card Γ * (Fintype.card Λ + 1) := by
  simp only [Site, TableauTM0.Cell, Fintype.card_prod, Fintype.card_bool, Fintype.card_option]
  ring

def ok (M : TM0.Machine Γ Λ) (left : Γ)
    (p : WangPatchCompiler.Patch (Fintype.card (Site Γ Λ))) : Bool :=
  let f := (labels Γ Λ).symm
  decide (Local M left (f p.1.1) (f p.1.2.1) (f p.1.2.2) (f p.2.2.1))

def marked (Γ Λ : Type) [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ] :
    Fin (Fintype.card (Site Γ Λ)) → Bool := fun i => ((labels Γ Λ).symm i).marked

def tiles (M : TM0.Machine Γ Λ) (left : Γ) : Wang.TileSet :=
  WangPatchCompiler.compile (ok M left)

def marks (M : TM0.Machine Γ Λ) (left : Γ) : Finset (Fin (tiles M left).length) :=
  designated (ok M left) (marked Γ Λ)

theorem ok_at (M : TM0.Machine Γ Λ) (left : Γ) (s : ℤ → ℤ → Site Γ Λ) (x y : ℤ) :
    ok M left (windowAt (fun a b => labels Γ Λ (s a b)) x y) = true ↔ At M left s x y := by
  simp only [ok, windowAt, WangPatchCompiler.patchAt, At, Equiv.symm_apply_apply,
    decide_eq_true_eq, sub_add_cancel, show x - 1 + 2 = x + 1 by omega]

theorem designated_iff_marked_plane (M : TM0.Machine Γ Λ) (left : Γ) :
    HasDesignatedPeriodicTiling (tiles M left) (marks M left) ↔ MarkedPlane M left := by
  change HasDesignatedPeriodicTiling (WangPatchCompiler.compile (ok M left))
    (designated (ok M left) (marked Γ Λ)) ↔ _
  rw [compile_marked_correct]
  let e := labels Γ Λ
  constructor
  · rintro ⟨f, m, n, hm, hn, hx, hy, hf, hmark⟩
    let s (x y : ℤ) := e.symm (f x y)
    refine ⟨s, m, n, hm, hn, fun x y => congrArg e.symm (hx x y),
      fun x y => congrArg e.symm (hy x y), ?_, hmark⟩
    intro x y
    apply (ok_at M left s x y).mp
    simpa only [s, e, Equiv.apply_symm_apply] using hf x y
  · rintro ⟨s, m, n, hm, hn, hx, hy, hs, hmark⟩
    let f (x y : ℤ) := e (s x y)
    refine ⟨f, m, n, hm, hn, fun x y => congrArg e (hx x y),
      fun x y => congrArg e (hy x y), fun x y => (ok_at M left s x y).mpr (hs x y), ?_⟩
    simpa only [marked, f, e, Equiv.symm_apply_apply] using hmark

theorem halts_of_designated_tiling (M : TM0.Machine Γ Λ) (left : Γ)
    (h : HasDesignatedPeriodicTiling (tiles M left) (marks M left)) :
    (TM0.eval M [left]).Dom := halts_of_marked_plane ((designated_iff_marked_plane M left).mp h)

theorem tile_count (M : TM0.Machine Γ Λ) (left : Γ) :
    (tiles M left).length ≤ (4 * Fintype.card Γ * (Fintype.card Λ + 1)) ^ 6 := by
  rw [← alphabet_size]
  exact compiled_tile_count (ok M left)

theorem forbidden_count (M : TM0.Machine Γ Λ) (left : Γ) (vertical : Bool) :
    (forbiddenPairs (tiles M left) vertical).length ≤
      (4 * Fintype.card Γ * (Fintype.card Λ + 1)) ^ 12 := by
  rw [← alphabet_size]
  exact compiled_forbidden_count (ok M left) vertical

end HaltingLCS.SeparatorWindowCompiler

#print axioms HaltingLCS.SeparatorWindowCompiler.designated_iff_marked_plane
#print axioms HaltingLCS.SeparatorWindowCompiler.halts_of_designated_tiling
#print axioms HaltingLCS.SeparatorWindowCompiler.tile_count
#print axioms HaltingLCS.SeparatorWindowCompiler.forbidden_count
