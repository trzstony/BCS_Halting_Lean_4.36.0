module

public import Papers.LowTotalDegree.BCSHalting.PrimitiveTableauRules
import Mathlib.Tactic

/-! Primitive recursive generation of exactly the existing Wang tiles
from the fixed machine and the variable input tape. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveTableauCompiler

open Primrec Turing TableauPeriodicRules PrimitiveTableauAlphabet PrimitiveTableauRules
open PrimitiveWangPatches

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def windowMap {A B : Type} (f : A → B) (p : Window A) : Window B :=
  ((f p.1.1, f p.1.2.1, f p.1.2.2), (f p.2.1, f p.2.2.1, f p.2.2.2))

def fallback : Raw Γ Λ :=
  ((false, false, false, false, 0, (default, none)), none)

def lookup (input : List Γ) (j : ℕ) : Raw Γ Λ := (ordered input.length).getD j fallback

omit [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ] in
theorem lookup_exact (input : List Γ) (j : Fin (Fintype.card (Site Γ Λ input.length))) :
    lookup input j.val = rawOf ((labels (Γ := Γ) (Λ := Λ) input).symm j) := by
  have hj : j.val < (Encodable.sortedUniv (Site Γ Λ input.length)).length := by simpa using j.isLt
  have hj' : j.val < ((Encodable.sortedUniv (Site Γ Λ input.length)).map rawOf).length := by
    rw [List.length_map]
    exact hj
  rw [lookup, ordered_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  simp only [Option.getD_some, List.getElem_map]
  let := Encodable.decidableEqOfEncodable (Site Γ Λ input.length)
  rw [labels, Encodable.fintypeEquivFin, Equiv.symm_trans_apply, Equiv.symm_symm,
    List.Nodup.getEquivOfForallMemList_apply]
  congr 1
  change (Encodable.sortedUniv (Site Γ Λ input.length)).get ⟨j.val, hj⟩ =
    (Encodable.sortedUniv (Site Γ Λ input.length)).get _
  congr 1
  apply Fin.ext
  rw [← Equiv.cast_symm, Equiv.cast_apply, Fin.cast_eq_cast']
  rfl

def wireOk (M : TM0.Machine Γ Λ) (input : List Γ) (p : Patch) : Bool :=
  rawOk M input (windowMap (lookup input) p)

theorem wireOk_exact (M : TM0.Machine Γ Λ) (input : List Γ)
    (p : WangPatchCompiler.Patch (Fintype.card (Site Γ Λ input.length))) :
    wireOk M input (asNat p) = ok M input p := by
  rcases p with ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [wireOk, asNat, windowMap, lookup_exact, ok, decide_eq_true_eq] using
    rawOk_exact M input ((labels (Γ := Γ) (Λ := Λ) input).symm a)
      ((labels (Γ := Γ) (Λ := Λ) input).symm b)
      ((labels (Γ := Γ) (Λ := Λ) input).symm c)
      ((labels (Γ := Γ) (Λ := Λ) input).symm d)
      ((labels (Γ := Γ) (Λ := Λ) input).symm e)
      ((labels (Γ := Γ) (Λ := Λ) input).symm f)

def wireCompile (M : TM0.Machine Γ Λ) (input : List Γ) : Wang.TileSet :=
  rawCompile ((ordered (Γ := Γ) (Λ := Λ) input.length).length) (wireOk M input)

theorem wireCompile_exact (M : TM0.Machine Γ Λ) (input : List Γ) :
    wireCompile M input = compile M input := by
  rw [wireCompile, ordered_eq, List.length_map, Encodable.length_sortedUniv, compile]
  exact rawCompile_eq _ _ (wireOk_exact M input)

private theorem windowMap_rec {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]
    (f : X → A → B) (hf : Primrec₂ f) :
    Primrec₂ fun x p => windowMap (f x) p := by
  let E := X × Window A
  have ha : Primrec fun z : E => z.2.1.1 := fst.comp (fst.comp snd)
  have hb : Primrec fun z : E => z.2.1.2.1 := fst.comp (snd.comp (fst.comp snd))
  have hc : Primrec fun z : E => z.2.1.2.2 := snd.comp (snd.comp (fst.comp snd))
  have hd : Primrec fun z : E => z.2.2.1 := fst.comp (snd.comp snd)
  have he : Primrec fun z : E => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hh : Primrec fun z : E => z.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  exact ((hf.comp fst ha).pair ((hf.comp fst hb).pair (hf.comp fst hc))).pair
    ((hf.comp fst hd).pair ((hf.comp fst he).pair (hf.comp fst hh)))

omit [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ] in
theorem lookup_rec : Primrec₂ (lookup (Γ := Γ) (Λ := Λ)) :=
  (list_getD fallback).comp (ordered_rec.comp (list_length.comp fst)) snd

theorem wireOk_rec (M : TM0.Machine Γ Λ) : Primrec₂ (wireOk M) :=
  (rawOk_rec M).comp fst (windowMap_rec (lookup (Γ := Γ) (Λ := Λ)) lookup_rec)

theorem wireCompile_rec (M : TM0.Machine Γ Λ) : Primrec (wireCompile M) :=
  rawCompile_rec _ _ (list_length.comp (ordered_rec.comp list_length)) (wireOk_rec M)

theorem compile_rec (M : TM0.Machine Γ Λ) : Primrec (compile M) :=
  (wireCompile_rec M).of_eq (wireCompile_exact M)

end Papers.LowTotalDegree.BCSHalting.PrimitiveTableauCompiler
