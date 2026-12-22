module

public import Mathlib.Computability.RE
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Fixed finite loops with a total computable predicate do not impose a
primitive-recursive restriction on that predicate. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AbstractSOSListComputable

open Computable

variable {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]

omit [Primcodable β] [Primcodable σ] in
private theorem foldl_rec_eq_take (l : List β) (f : σ → β → σ) (v : σ) (n : ℕ)
    (hn : n ≤ l.length) :
    Nat.rec v (fun j z => l[j]?.elim z (f z)) n = (l.take n).foldl f v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < l.length := Nat.lt_of_succ_le hn
    change l[k]?.elim (Nat.rec v (fun j z => l[j]?.elim z (f z)) k)
      (f (Nat.rec v (fun j z => l[j]?.elim z (f z)) k)) = _
    rw [ih (Nat.le_of_lt hk),
      List.take_succ_eq_append_getElem hk, List.foldl_append, getElem?_pos l k hk]
    rfl

theorem list_foldl {l : α → List β} {v : α → σ} {f : α → σ × β → σ}
    (hl : Computable l) (hv : Computable v) (hf : Computable₂ f) :
    Computable fun a => (l a).foldl (fun x b => f a (x,b)) (v a) := by
  have hlen := Primrec.list_length.to_comp.comp hl
  have hp : Computable fun z : α × (ℕ × σ) => (l z.1)[z.2.1]? :=
    Primrec.list_getElem?.to_comp.comp (hl.comp fst) (fst.comp snd)
  have hstep : Computable fun z : (α × (ℕ × σ)) × β => f z.1.1 (z.1.2.2,z.2) :=
    hf.comp (fst.comp fst) ((snd.comp (snd.comp fst)).pair snd)
  have hnext : Computable₂ fun a : α => fun z : ℕ × σ =>
      (l a)[z.1]?.elim z.2 (fun b => f a (z.2,b)) :=
    (Computable.option_casesOn hp (snd.comp snd) hstep.to₂).of_eq fun z => by
      change (l z.1)[z.2.1]?.casesOn z.2.2 (fun b => f z.1 (z.2.2,b)) =
        (l z.1)[z.2.1]?.elim z.2.2 (fun b => f z.1 (z.2.2,b))
      cases (l z.1)[z.2.1]? <;> rfl
  apply (Computable.nat_rec hlen hv hnext).of_eq
  intro a
  simpa only [List.take_length] using
    foldl_rec_eq_take (l a) (fun x b => f a (x,b)) (v a) (l a).length le_rfl

theorem list_foldr {l : α → List β} {v : α → σ} {f : α → β × σ → σ}
    (hl : Computable l) (hv : Computable v) (hf : Computable₂ f) :
    Computable fun a => (l a).foldr (fun b x => f a (b,x)) (v a) :=
  (list_foldl (Primrec.list_reverse.to_comp.comp hl) hv
    (hf.comp fst ((snd.pair fst).comp snd)).to₂).of_eq
    (fun _ => List.foldl_reverse)

theorem list_map {l : α → List β} {f : α → β → σ}
    (hl : Computable l) (hf : Computable₂ f) :
    Computable fun a => (l a).map (f a) := by
  apply (list_foldr hl (const []) ((Primrec.list_cons.to_comp.comp
    (hf.comp fst (fst.comp snd)) (snd.comp snd)).to₂)).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b t ih => simp only [List.foldr_cons, List.map_cons, ih]

theorem list_flatMap {l : α → List β} {f : α → β → List σ}
    (hl : Computable l) (hf : Computable₂ f) :
    Computable fun a => (l a).flatMap (f a) := by
  apply (list_foldr hl (const []) ((Primrec.list_append.to_comp.comp
    (hf.comp fst (fst.comp snd)) (snd.comp snd)).to₂)).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b t ih => simp only [List.foldr_cons, List.flatMap_cons, ih]

theorem list_filter {l : α → List β} {p : α → β → Bool}
    (hl : Computable l) (hp : Computable₂ p) :
    Computable fun a => (l a).filter (p a) := by
  apply (list_foldr hl (const []) (Computable.cond (hp.comp fst (fst.comp snd))
    (Primrec.list_cons.to_comp.comp (fst.comp snd) (snd.comp snd))
    (snd.comp snd)).to₂).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b t ih =>
    simp only [List.foldr_cons, List.filter_cons, ih]
    cases p a b <;> rfl

theorem list_all {l : α → List β} {p : α → β → Bool}
    (hl : Computable l) (hp : Computable₂ p) :
    Computable fun a => (l a).all (p a) := by
  apply (list_foldr hl (const true) ((Primrec.and.to_comp.comp
    (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂)).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b t ih => simp only [List.foldr_cons, List.all_cons, ih]

end Papers.LowTotalDegree.BCSHalting.AbstractSOSListComputable
