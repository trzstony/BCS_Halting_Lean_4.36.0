module

public import Papers.LowTotalDegree.BCSHalting.PrecisionGateComputability
import Mathlib.Tactic

/-! A primitive recursive evaluator for raw postfix circuits, preserving
the exact root-first gate trace (including every repeated gate). -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCircuitPrograms

open Primrec PrecisionGateLists PrecisionGateComputability
open FourRelatorCompiler (Generator)

abbrev Token := Fin 7
abbrev Entry := P × List P
abbrev Stack := List Entry

def program : RelatorExpr Generator → List Token
  | .one => [0]
  | .var .x => [1]
  | .var .y => [2]
  | .var .z => [3]
  | .add a b => program a ++ program b ++ [4]
  | .sub a b => program a ++ program b ++ [5]
  | .mul a b => program a ++ program b ++ [6]

def push (p : P) (s : Stack) : Stack := (p, [p]) :: s

def mergePair (op : P → P → P) (r : Entry) : Stack → Stack
  | [] => []
  | l :: s =>
    let p := op l.1 r.1
    (p, p :: (l.2 ++ r.2)) :: s

def merge (op : P → P → P) : Stack → Stack
  | [] => []
  | r :: s => mergePair op r s

def step (t : Token) : Stack → Stack :=
  ![push [[]], push [[.x]], push [[.y]], push [[.z]], merge plus, merge plus, merge times] t

theorem run_program (p : RelatorExpr Generator) (s : Stack) :
    (program p).foldl (fun a t => step t a) s =
      (evaluate p, (syntaxGates p).map evaluate) :: s := by
  induction p generalizing s with
  | one => rfl
  | var g => cases g <;> rfl
  | add p q hp hq =>
    rw [program, List.foldl_append, List.foldl_append, hp, hq]
    simp only [List.foldl_cons, List.foldl_nil, evaluate, syntaxGates,
      List.map_cons, List.map_append]
    rfl
  | sub p q hp hq =>
    rw [program, List.foldl_append, List.foldl_append, hp, hq]
    simp only [List.foldl_cons, List.foldl_nil, evaluate, syntaxGates,
      List.map_cons, List.map_append]
    rfl
  | mul p q hp hq =>
    rw [program, List.foldl_append, List.foldl_append, hp, hq]
    simp only [List.foldl_cons, List.foldl_nil, evaluate, syntaxGates,
      List.map_cons, List.map_append]
    rfl

def trace (p : List Token) : List P :=
  ((p.foldl (fun a t => step t a) []).head?.getD ([], [])).2

theorem trace_program (p : RelatorExpr Generator) :
    trace (program p) = (syntaxGates p).map evaluate := by
  rw [trace, run_program]
  rfl

def gatePrograms (ps : List (List Token)) : List P := constants ++ ps.flatMap trace

theorem gatePrograms_exact (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator) :
    gatePrograms ((w :: List.ofFn f).map program) = gateValues f w := by
  rw [gatePrograms, gateValues, List.flatMap_map, List.map_flatMap]
  simp only [trace_program]

private theorem push_rec (p : P) : Primrec (push p) := list_cons.comp (const (p, [p])) .id

private theorem mergePair_rec (op : P → P → P) (h : Primrec₂ op) : Primrec₂ (mergePair op) := by
  have hr : Primrec (fun a : (Entry × Stack) × (Entry × Stack) => a.1.1) := fst.comp fst
  have hl : Primrec (fun a : (Entry × Stack) × (Entry × Stack) => a.2.1) := fst.comp snd
  have hp := h.comp (fst.comp hl) (fst.comp hr)
  have ht := list_append.comp (snd.comp hl) (snd.comp hr)
  apply (list_casesOn snd (const []) <| to₂ <|
    list_cons.comp (hp.pair (list_cons.comp hp ht)) (snd.comp snd)).of_eq
  rintro ⟨r, _ | ⟨l, s⟩⟩ <;> rfl

private theorem merge_rec (op : P → P → P) (h : Primrec₂ op) : Primrec (merge op) := by
  apply (list_casesOn .id (const []) <|
    ((mergePair_rec op h).comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
  rintro (_ | ⟨r, s⟩) <;> rfl

theorem step_rec : Primrec₂ step := by
  apply fin_curry₁.mpr
  intro t
  fin_cases t
  · exact push_rec [[]]
  · exact push_rec [[.x]]
  · exact push_rec [[.y]]
  · exact push_rec [[.z]]
  · exact merge_rec plus plus_rec
  · exact merge_rec plus plus_rec
  · exact merge_rec times times_rec

theorem trace_rec : Primrec trace :=
  snd.comp <| option_getD.comp
    (list_head?.comp (list_foldl .id (const []) <|
      (step_rec.comp (snd.comp snd) (fst.comp snd)).to₂))
    (const ([], []))

theorem gatePrograms_rec : Primrec gatePrograms :=
  list_append.comp (const constants) (list_flatMap .id (trace_rec.comp snd).to₂)

end Papers.LowTotalDegree.BCSHalting.PrecisionCircuitPrograms
