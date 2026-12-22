module

public import Mathlib.Computability.RE
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Parameterized mapping of a finite list by a total computable function.
The finite loop can call an unbounded (but terminating) search per entry. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComputableListMap

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

theorem range_map (length : A → ℕ) (g : A → ℕ → C) (hl : Computable length)
    (hg : Computable₂ g) : Computable fun a => (List.range (length a)).map (g a) := by
  have hstep : Computable₂ fun a (p : ℕ × List C) => p.2 ++ [g a p.1] :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  apply (Computable.nat_rec hl (Computable.const []) hstep).of_eq
  intro a
  induction length a with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, ih]

omit [Primcodable B] in
private theorem getD_range (l : List B) (d : B) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, ih]

theorem list_map (f : A → List B) (g : A → B → C) (d : B) (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have hstep : Computable₂ fun a (i : ℕ) => g a ((f a).getD i d) :=
    (hg.comp Computable.fst
      ((Primrec.list_getD d).to_comp.comp (hf.comp Computable.fst) Computable.snd)).to₂
  apply (range_map _ _ (Computable.list_length.comp hf) hstep).of_eq
  intro a
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map (g a)) (getD_range (f a) d)

end Papers.LowTotalDegree.BCSHalting.ComputableListMap
