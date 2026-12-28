/- Port of Xingjian Zhang’s user-supplied Dec 28 quadratic manuscript proof, from Lean 4.19 to pinned 4.36.0. -/
import Mathlib.Computability.Halting
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Optimality in Section 3.1. A row is a list of variable indices and
one constant bit. Repeated indices are allowed. A code consists of
the number of variables, the marker and the list of equations. Values
at out-of-range indices are zero. We prove actual computable decidability
by finite enumeration, without a running-time claim for that algorithm. -/

namespace HaltingLCS.NativeRevisionAffineBarrier
local notation "F" => ZMod 2
abbrev Row := List ℕ × Bool
abbrev System := ℕ × Row × List Row

variable {V : Type} [AddCommGroup V] [Module F V]
private theorem one_on {u : V} (hu : u ≠ 0) : ∃ f : Module.Dual F V, f u = 1 := by
  by_contra! h
  apply hu
  apply (Module.forall_dual_apply_eq_zero_iff F u).mp
  intro f
  exact (show ∀ a : F, a ≠ 1 → a = 0 by decide) _ (h f)

theorem both {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ f : Module.Dual F V, f u = 1 ∧ f w = 1 := by
  obtain ⟨f,hf⟩ := one_on hu
  obtain ⟨g,hg⟩ := one_on hw
  have cases₂ : ∀ a : F, a = 1 ∨ a = 0 := by decide
  rcases cases₂ (f w) with h|h
  · exact ⟨f,hf,h⟩
  rcases cases₂ (g u) with k|k
  · exact ⟨g,k,hg⟩
  exact ⟨f+g,by simp [hf,k],by simp [hg,h]⟩

def ev {R : Type} [Ring R] (x : List R) (r : Row) : R :=
  r.1.foldr (fun i y => x.getD i 0 + y) (bif r.2 then 1 else 0)

def Feasible (s : System) : Prop :=
  ∃ (R : Type) (_ : Ring R) (_ : Algebra F R) (_ : Finite R) (x : List R),
    x.length = s.1 ∧ ev x s.2.1 ≠ 0 ∧ ∀ r ∈ s.2.2, ev x r = 0

def bit (a : F) : Bool := decide (a = 1)
def val (b : Bool) : F := bif b then 1 else 0

private theorem lift_ev {R : Type} [Ring R] [Algebra F R] (f : Module.Dual F R)
    (hf : f 1 = 1) (x : List R) (r : Row) :
    ev (x.map f) r = f (ev x r) := by
  rcases r with ⟨is,b⟩
  unfold ev
  dsimp only
  induction is with
  | nil => cases b <;> simp [hf]
  | cons i is ih =>
    rw [List.foldr_cons,List.foldr_cons,ih,map_add]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases x[i]? <;> simp

theorem scalar_iff (s : System) :
    Feasible s ↔ ∃ v : List Bool, v.length = s.1 ∧ ev (v.map val) s.2.1 = 1 ∧
      ∀ r ∈ s.2.2, ev (v.map val) r = 0 := by
  constructor
  · rintro ⟨R,inst,alg,fin,x,len,w,H⟩
    let : Nontrivial R := ⟨ev x s.2.1,0,w⟩
    obtain ⟨f,hf,hg⟩ := both (one_ne_zero : (1:R) ≠ 0) w
    refine ⟨(x.map f).map bit,by simpa using len,?_⟩
    have vb : val ∘ bit = id := by funext a; exact (show ∀ z : F, val (bit z) = z by decide) a
    rw [List.map_map,vb,List.map_id,lift_ev f hf,hg]
    exact ⟨rfl,fun r hr => by rw [lift_ev f hf,H r hr,map_zero]⟩
  · rintro ⟨v,hl,hw,hh⟩
    exact ⟨F,inferInstance,inferInstance,inferInstance,v.map val,by simpa using hl,
      by rw [hw]; exact one_ne_zero,hh⟩

def vectors (n : ℕ) : List (List Bool) :=
  Nat.rec [[]] (fun _ z => z.map (false :: ·) ++ z.map (true :: ·)) n

theorem mem_vectors (v : List Bool) (n : ℕ) : v ∈ vectors n ↔ v.length = n := by
  induction n generalizing v with
  | zero => simp [vectors]
  | succ n ih =>
    change v ∈ (vectors n).map (false :: ·) ++ (vectors n).map (true :: ·) ↔ _
    cases v with
    | nil => simp
    | cons b v => cases b <;> simp [ih]

def check (v : List Bool) (r : Row) : Bool :=
  r.1.foldr (fun i y => bif v.getD i false then (bif y then false else true) else y) r.2

theorem eval_check (v : List Bool) (r : Row) : val (check v r) = ev (v.map val) r := by
  rcases r with ⟨is,b⟩
  unfold check ev
  dsimp only
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons,List.foldr_cons,← ih]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
    generalize v[i]? = z
    generalize List.foldr _ b is = t
    cases z with
    | none => simp [val]
    | some a => cases a <;> cases t <;> decide

def allZero (v : List Bool) (rs : List Row) : Bool :=
  rs.foldr (fun r b => bif check v r then false else b) true

def accepts (s : System) : Bool :=
  (vectors s.1).foldr (fun v b => bif check v s.2.1 then
    (bif allZero v s.2.2 then true else b) else b) false


private theorem zero_iff (v : List Bool) (rs : List Row) :
    allZero v rs = true ↔ ∀ r ∈ rs, ev (v.map val) r = 0 := by
  induction rs with
  | nil => simp [allZero]
  | cons r rs ih =>
    change (bif check v r then false else allZero v rs) = true ↔ _
    rw [List.forall_mem_cons,← eval_check,← ih]
    cases check v r <;> simp [val]

theorem correct (s : System) : accepts s = true ↔ Feasible s := by
  rw [scalar_iff]
  simp_rw [← mem_vectors]
  unfold accepts
  generalize vectors s.1 = vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldr_cons,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [← eval_check,← zero_iff,← ih]
    cases check v s.2.1 <;> cases allZero v s.2.2 <;> simp [val]

open Primrec in
theorem vectors_pr : Primrec vectors := by
  let step : ℕ → ℕ × List (List Bool) → List (List Bool) :=
    fun _ t => t.2.map (false :: ·) ++ t.2.map (true :: ·)
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    exact list_append.comp
      (list_map (g := fun _ v => false :: v) (snd.comp snd)
        (Primrec₂.mk (list_cons.comp (const false) snd)))
      (list_map (g := fun _ v => true :: v) (snd.comp snd)
        (Primrec₂.mk (list_cons.comp (const true) snd)))
  exact (nat_rec (const [[]]) hs).comp Primrec.id Primrec.id

open Primrec in
theorem check_pr : Primrec₂ check := by
  apply Primrec₂.mk
  apply list_foldr (h := fun (t : List Bool × Row) (u : ℕ × Bool) => bif t.1.getD u.1 false then
    (bif u.2 then false else true) else u.2) (fst.comp snd) (snd.comp snd)
  exact Primrec₂.mk (cond ((list_getD false).comp (fst.comp fst) (fst.comp snd))
    (cond (snd.comp snd) (const false) (const true)) (snd.comp snd))


open Primrec in
theorem allZero_pr : Primrec₂ allZero := by
  apply Primrec₂.mk
  apply list_foldr (h := fun t u => bif check t.1 u.1 then false else u.2) snd (const true)
  exact Primrec₂.mk (cond (check_pr.comp (fst.comp fst) (fst.comp snd)) (const false)
    (snd.comp snd))

open Primrec in
theorem accepts_pr : Primrec accepts := by
  apply list_foldr (h := fun (s : System) (u : List Bool × Bool) => bif check u.1 s.2.1 then
    (bif allZero u.1 s.2.2 then true else u.2) else u.2) (vectors_pr.comp fst) (const false)
  exact Primrec₂.mk (cond (check_pr.comp (fst.comp snd) (fst.comp (snd.comp fst)))
    (cond (allZero_pr.comp (fst.comp snd) (snd.comp (snd.comp fst))) (const true)
      (snd.comp snd)) (snd.comp snd))

theorem decidable_feasibility : ComputablePred Feasible :=
  ComputablePred.computable_iff.mpr ⟨accepts,accepts_pr.to_comp,
    funext fun s => propext (correct s).symm⟩

open Nat.Partrec in
theorem no_affine_reduction (input : ℕ) :
    ¬ ∃ f : Code → System, Computable f ∧ ∀ c, (c.eval input).Dom ↔ Feasible (f c) := by
  rintro ⟨f,hf,h⟩
  apply ComputablePred.halting_problem input
  exact ComputablePred.computable_iff.mpr ⟨accepts ∘ f,accepts_pr.to_comp.comp hf,
    funext fun c => propext ((h c).trans (correct (f c)).symm)⟩

#print axioms scalar_iff
#print axioms decidable_feasibility
#print axioms no_affine_reduction
end HaltingLCS.NativeRevisionAffineBarrier

