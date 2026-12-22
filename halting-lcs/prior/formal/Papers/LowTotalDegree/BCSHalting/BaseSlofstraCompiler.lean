module

public import Papers.LowTotalDegree.BCSHalting.BaseGameCompleteness
public import Papers.LowTotalDegree.BCSHalting.BaseSlofstraForward
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Matrix.Composition
import Mathlib.Tactic

/-! A typed finite compiler implementing the two stages of the Slofstra
linear-plus-conjugacy construction. Extra variables and equation indices
are disjoint by construction. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseSlofstraCompiler

open Finset Matrix BaseGame BaseSlofstraForward
open scoped BigOperators

structure Conjugacy (V : Type) where
  conjugator : V
  source : V
  target : V

def Conjugacy.Holds {V R : Type} [Mul R] (c : Conjugacy V) (f : V → R) : Prop :=
  f c.conjugator * f c.source * f c.conjugator = f c.target

structure Triple (V : Type) where
  a : V
  b : V
  c : V
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

def Triple.support {V : Type} [DecidableEq V] (T : Triple V) : Finset V :=
  [T.a, T.b, T.c].toFinset

theorem Triple.support_nonempty {V : Type} [DecidableEq V] (T : Triple V) :
    T.support.Nonempty :=
  ⟨T.a, by simp [Triple.support]⟩

def signedOne (R : Type) [One R] [Neg R] (b : Bool) : R :=
  if b then -1 else 1

variable {X Y V W R S C : Type}

/-- An exact signed row solution over any star ring. This extra generality
allows both doublings to be applied before flattening the block matrices. -/
structure Solution (D : Layout X V) (R : Type) [Ring R] [StarRing R] where
  val : V → R
  reflects : ∀ j, IsReflection (val j)
  rowCommute : ∀ x j, j ∈ D.support x → ∀ k, k ∈ D.support x →
    Commute (val j) (val k)
  rowProduct : ∀ x, (D.support x).noncommProd val
    (fun j hj k hk _ => rowCommute x j hj k hk) = signedOne R (D.rhs x)

/-- Keep the old rows and adjoin a collection of homogeneous three-variable rows. -/
def adjoin [DecidableEq W] (D : Layout X V) (old : V ↪ W) (extra : Y → Triple W) :
    Layout (X ⊕ Y) W where
  support := Sum.elim (fun x => (D.support x).map old) (fun y => (extra y).support)
  rhs := Sum.elim D.rhs (fun _ => false)
  nonempty := Sum.rec (fun x => (D.nonempty x).map) (fun y => (extra y).support_nonempty)

variable [Ring R] [StarRing R] [Ring S] [StarRing S]

omit [StarRing R] [StarRing S] in
private theorem map_signedOne (F : R →+* S) (b : Bool) :
    F (signedOne R b) = signedOne S b := by
  cases b <;> simp [signedOne]

omit [StarRing R] [StarRing S] in
private theorem noncommProd_map_index {D : Finset V} (old : V ↪ W) (U : W → S)
    (p : ((D.map old : Finset W) : Set W).Pairwise (Function.onFun Commute U)) :
    (D.map old).noncommProd U p =
      D.noncommProd (fun v => U (old v)) (fun _ hj _ hk hne =>
        p (Finset.mem_map_of_mem _ hj) (Finset.mem_map_of_mem _ hk) (old.injective.ne hne)) := by
  simp only [Finset.noncommProd, Finset.map_val, Multiset.map_map, Function.comp_def]

set_option backward.isDefEq.respectTransparency false in
/-- Transfer an old solution by a ring homomorphism and check the new rows
by their ordered triple products. Reflections imply all pairwise commutations
on each added row. -/
def adjoinSolution [DecidableEq W] {D : Layout X V} (A : Solution D R)
    (old : V ↪ W) (extra : Y → Triple W) (F : R →+* S) (U : W → S)
    (hU : ∀ j, IsReflection (U j)) (hOld : ∀ j, U (old j) = F (A.val j))
    (hExtra : ∀ y, let T := extra y; U T.a * U T.b * U T.c = 1) :
    Solution (adjoin D old extra) S where
  val := U
  reflects := hU
  rowCommute x j hj k hk := by
    cases x with
    | inl x =>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hk
      rw [hOld, hOld]
      exact (A.rowCommute x i hi l hl).map F
    | inr y =>
      let T := extra y
      have hj' : j ∈ [T.a, T.b, T.c] := List.mem_toFinset.mp hj
      have hk' : k ∈ [T.a, T.b, T.c] := List.mem_toFinset.mp hk
      obtain ⟨hab, hac, hbc⟩ := triple_commute (hU T.a) (hU T.b) (hU T.c) (hExtra y)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj' hk'
      rcases hj' with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;>
        first | exact Commute.refl _ | exact hab | exact hac | exact hbc |
          exact hab.symm | exact hac.symm | exact hbc.symm
  rowProduct x := by
    cases x with
    | inl x =>
      change (D.support x |>.map old).noncommProd U _ = signedOne S (D.rhs x)
      rw [noncommProd_map_index]
      let p : ((D.support x : Finset V) : Set V).Pairwise (Function.onFun Commute A.val) :=
        fun j hj k hk _ => A.rowCommute x j hj k hk
      calc
        _ = (D.support x).noncommProd (fun v => F (A.val v)) _ := by
          exact Finset.noncommProd_congr rfl (fun v _ => hOld v) _
        _ = F ((D.support x).noncommProd A.val p) :=
          (Finset.map_noncommProd _ _ p F).symm
        _ = signedOne S (D.rhs x) := by rw [A.rowProduct, map_signedOne]
    | inr y =>
      let T := extra y
      have hNodup : [T.a, T.b, T.c].Nodup := by
        simp [List.nodup_cons, T.ab, T.ac, T.bc]
      change [T.a, T.b, T.c].toFinset.noncommProd U _ = _
      rw [Finset.noncommProd_toFinset _ U _ hNodup]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ← mul_assoc]
      exact hExtra y

inductive NiceVar (V C : Type)
  | old : V → NiceVar V C
  | y : V → NiceVar V C
  | z : V → NiceVar V C
  | w : V → NiceVar V C
  | f : NiceVar V C
  | cross : C → NiceVar V C
  deriving DecidableEq, Fintype

def niceOld : V ↪ NiceVar V C := ⟨NiceVar.old, fun _ _ h => NiceVar.old.inj h⟩

abbrev NiceExtra (V C : Type) := V ⊕ V ⊕ C

def niceExtra (c : C → Conjugacy V) : NiceExtra V C → Triple (NiceVar V C)
  | .inl j => ⟨.old j, .y j, .z j, by simp, by simp, by simp⟩
  | .inr (.inl j) => ⟨.old j, .f, .w j, by simp, by simp, by simp⟩
  | .inr (.inr k) => ⟨.y (c k).source, .z (c k).target, .cross k, by simp, by simp, by simp⟩

def niceLayout [DecidableEq V] [DecidableEq C] (D : Layout X V)
    (c : C → Conjugacy V) : Layout (X ⊕ NiceExtra V C) (NiceVar V C) :=
  adjoin D niceOld (niceExtra c)

def niceConjugacy (c : C → Conjugacy V) : V ⊕ C → Conjugacy (NiceVar V C)
  | .inl j => ⟨.f, .y j, .z j⟩
  | .inr k => ⟨.w (c k).conjugator, .y (c k).source, .z (c k).target⟩

omit [StarRing R] in
def niceVal (c : C → Conjugacy V) (A : V → R) : NiceVar V C → Blocks R
  | .old j => double (A j)
  | .y j => niceY (A j)
  | .z j => niceZ (A j)
  | .w j => niceW (A j)
  | .f => niceF
  | .cross k => niceY (A (c k).source) * niceZ (A (c k).target)

def niceSolution [DecidableEq V] [DecidableEq C] {D : Layout X V}
    (c : C → Conjugacy V) (A : Solution D R) :
    Solution (niceLayout D c) (Blocks R) := by
  refine adjoinSolution A niceOld (niceExtra c) double (niceVal c A.val) ?_ (fun _ => rfl) ?_
  · intro j
    cases j with
    | old j => exact (nice_reflections (A.reflects j)).1
    | y j => exact (nice_reflections (A.reflects j)).2.1
    | z j => exact (nice_reflections (A.reflects j)).2.2.1
    | w j => exact (nice_reflections (A.reflects j)).2.2.2.1
    | f => exact reflect_off_same reflect_one
    | cross k =>
      exact reflect_mul (nice_reflections (A.reflects (c k).source)).2.1
        (nice_reflections (A.reflects (c k).target)).2.2.1 (niceY_commute_niceZ _ _)
  · rintro (j | j | k)
    · change double (A.val j) * niceY (A.val j) * niceZ (A.val j) = 1
      rw [mul_assoc, niceY_niceZ]
      exact (nice_reflections (A.reflects j)).1.2
    · change double (A.val j) * niceF * niceW (A.val j) = 1
      rw [mul_assoc, niceF_niceW]
      exact (nice_reflections (A.reflects j)).1.2
    · change (niceY (A.val (c k).source) * niceZ (A.val (c k).target)) *
        (niceY (A.val (c k).source) * niceZ (A.val (c k).target)) = 1
      exact (reflect_mul (nice_reflections (A.reflects (c k).source)).2.1
        (nice_reflections (A.reflects (c k).target)).2.2.1 (niceY_commute_niceZ _ _)).2

theorem niceRelations [DecidableEq V] [DecidableEq C] {D : Layout X V}
    (c : C → Conjugacy V) (A : Solution D R) (h : ∀ k, (c k).Holds A.val) (i : V ⊕ C) :
    let n := niceConjugacy c i
    n.Holds (niceSolution c A).val ∧
      Commute ((niceSolution c A).val n.source) ((niceSolution c A).val n.target) := by
  cases i with
  | inl j =>
    exact ⟨niceF_conj (A.val j), niceY_commute_niceZ (A.val j) (A.val j)⟩
  | inr k => exact ⟨niceW_conj (A.reflects (c k).conjugator) (h k), niceY_commute_niceZ _ _⟩

inductive SixVar (V C : Type)
  | old : V → SixVar V C
  | aux : C → Fin 7 → SixVar V C
  deriving DecidableEq, Fintype

def sixOld : V ↪ SixVar V C := ⟨SixVar.old, fun _ _ h => SixVar.old.inj h⟩

def sixTriple (c : Conjugacy V) (k : C) (i : Fin 6) : Triple (SixVar V C) :=
  ![⟨.old c.conjugator, .aux k 0, .aux k 1, by simp, by simp, by simp⟩,
    ⟨.old c.source, .aux k 1, .aux k 2, by simp, by simp, by simp⟩,
    ⟨.aux k 2, .aux k 3, .aux k 4, by simp, by simp, by simp⟩,
    ⟨.old c.conjugator, .aux k 4, .aux k 5, by simp, by simp, by simp⟩,
    ⟨.old c.target, .aux k 5, .aux k 6, by simp, by simp, by simp⟩,
    ⟨.aux k 0, .aux k 3, .aux k 6, by simp, by simp, by simp⟩] i

def sixExtra (c : C → Conjugacy V) (ki : C × Fin 6) : Triple (SixVar V C) :=
  sixTriple (c ki.1) ki.1 ki.2

def sixLayout [DecidableEq V] [DecidableEq C] (D : Layout X V)
    (c : C → Conjugacy V) : Layout (X ⊕ (C × Fin 6)) (SixVar V C) :=
  adjoin D sixOld (sixExtra c)

omit [StarRing R] in
def sixVal (c : C → Conjugacy V) (A : V → R) : SixVar V C → Blocks R
  | .old j => double (A j)
  | .aux k i => sixAncilla (A (c k).conjugator) (A (c k).source) (A (c k).target) i

def sixSolution [DecidableEq V] [DecidableEq C] {D : Layout X V}
    (c : C → Conjugacy V) (A : Solution D R) (hRel : ∀ k, (c k).Holds A.val)
    (hNice : ∀ k, Commute (A.val (c k).source) (A.val (c k).target)) :
    Solution (sixLayout D c) (Blocks R) := by
  refine adjoinSolution A sixOld (sixExtra c) double (sixVal c A.val) ?_ (fun _ => rfl) ?_
  · rintro (j | ⟨k, i⟩)
    · exact reflect_diag (A.reflects j) (A.reflects j)
    · exact sixAncilla_reflection (A.reflects (c k).conjugator) (A.reflects (c k).source)
        (A.reflects (c k).target) (hNice k) i
  · rintro ⟨k, i⟩
    have hProd := fun l => (sixRow_valid (A.reflects (c k).conjugator)
      (A.reflects (c k).source) (A.reflects (c k).target) (hNice k) (hRel k) l).2.1
    fin_cases i
    · exact hProd 0
    · exact hProd 1
    · exact hProd 2
    · exact hProd 3
    · exact hProd 4
    · exact hProd 5

abbrev FinalVar (V C : Type) := SixVar (NiceVar V C) (V ⊕ C)
abbrev FinalRow (X V C : Type) := (X ⊕ NiceExtra V C) ⊕ ((V ⊕ C) × Fin 6)

def compile [DecidableEq V] [DecidableEq C] (D : Layout X V) (c : C → Conjugacy V) :
    Layout (FinalRow X V C) (FinalVar V C) :=
  sixLayout (niceLayout D c) (niceConjugacy c)

def compiledSolution [DecidableEq V] [DecidableEq C] {D : Layout X V}
    (c : C → Conjugacy V) (A : Solution D R) (h : ∀ k, (c k).Holds A.val) :
    Solution (compile D c) (Blocks (Blocks R)) :=
  sixSolution (niceConjugacy c) (niceSolution c A) (fun k => (niceRelations c A h k).1)
    (fun k => (niceRelations c A h k).2)

/-- Original variables are preserved as four identical blocks. -/
theorem compiledSolution_old [DecidableEq V] [DecidableEq C] {D : Layout X V}
    (c : C → Conjugacy V) (A : Solution D R) (h : ∀ k, (c k).Holds A.val) (j : V) :
    (compiledSolution c A h).val (.old (.old j)) = double (double (A.val j)) :=
  rfl

end Papers.LowTotalDegree.BCSHalting.BaseSlofstraCompiler
