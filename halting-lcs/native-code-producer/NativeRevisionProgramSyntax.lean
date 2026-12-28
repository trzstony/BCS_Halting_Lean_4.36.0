import NativeHaltingLCSComputability
import NativeGenericWireRecognition
import Mathlib.Computability.Halting

/-! The revised manuscript's exact preorder three-bit syntax.
The recognizer may search arbitrarily long; the polynomial reduction
only writes a fixed recognizer code and passes the original bits. -/
set_option maxHeartbeats 1000000
namespace HaltingLCS.NativeRevisionProgramSyntax

open Nat.Partrec (Code)
open Turing.MultiTapeTM
open NativeHaltingLCSSpecification

def triple (j : Fin 8) : List Bool :=
  [decide (j.val % 2 = 1), decide (j.val / 2 % 2 = 1), decide (j.val / 4 = 1)]

def progBits : Code → List Bool
  | .zero => triple 0
  | .succ => triple 1
  | .left => triple 2
  | .right => triple 3
  | .pair c d => triple 4 ++ (progBits c ++ progBits d)
  | .comp c d => triple 5 ++ (progBits c ++ progBits d)
  | .prec c d => triple 6 ++ (progBits c ++ progBits d)
  | .rfind' c => triple 7 ++ progBits c

theorem progPrim : Primrec progBits := by
  let join (i : Fin 8) := fun (_ _ _ : Code) (x y : List Bool) => triple i ++ (x ++ y)
  have hj (i : Fin 8) : Primrec (fun a : Code × Code × Code × List Bool × List Bool =>
      join i a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
    Primrec.list_append.comp (.const _) (Primrec.list_append.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))))
  let unary := fun (_ _ : Code) (x : List Bool) => triple 7 ++ x
  have hu : Primrec (fun a : Code × Code × List Bool => unary a.1 a.2.1 a.2.2) :=
    Primrec.list_append.comp (.const _) (Primrec.snd.comp .snd)
  refine (Code.primrec_recOn (pr := join 4) (co := join 5) (pc := join 6) (rf := unary)
    Primrec.id (.const (triple 0)) (.const (triple 1)) (.const (triple 2))
    (.const (triple 3)) (hj _) (hj _) (hj _) hu).of_eq ?_
  intro c
  induction c <;> simp_all only [join, unary, progBits, id_eq]

theorem triple_inj : Function.Injective triple := by
  show ∀ ⦃i j : Fin 8⦄, triple i = triple j → i = j
  decide

theorem triple_split {i j : Fin 8} {x y : List Bool} :
    triple i ++ x = triple j ++ y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    obtain ⟨e,f⟩ := List.append_inj h rfl
    exact ⟨triple_inj e,f⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem progPrefix (c d : Code) (x y : List Bool) :
    progBits c ++ x = progBits d ++ y → c = d ∧ x = y := by
  induction c generalizing d x y <;> cases d <;>
    simp [progBits,List.append_assoc,triple_split] <;> intro H
  all_goals
    first
    | rename_i _ _ ih jh _ _
      obtain ⟨rfl,h⟩ := ih _ _ _ H
      obtain ⟨rfl,rfl⟩ := jh _ _ _ h
      simp
    | rename_i _ ih _
      obtain ⟨rfl,rfl⟩ := ih _ _ _ H
      simp

def numberBits (n : ℕ) : List Bool := n.bits.flatMap fun b => bif b then triple 1 else triple 0

theorem numberPrim : Primrec numberBits := by
  have hn : Primrec Nat.bits := primrec_binaryNat.of_eq (fun n => encNat_apply n)
  exact Primrec.list_flatMap hn (Primrec.cond .snd (.const _) (.const _)).to₂

theorem flatMapDigit_inj : Function.Injective
    (fun w : List Bool => w.flatMap fun b => bif b then triple 1 else triple 0) := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => cases b <;> simp [triple] at h
  | cons a u ih =>
    cases v with
    | nil => cases a <;> simp [triple] at h
    | cons b v =>
      cases a <;> cases b <;> simp [triple_split] at h
      all_goals exact congrArg (List.cons _) (ih (by simpa using h))

theorem number_inj : Function.Injective numberBits := by
  intro n m h
  apply encNat.injective
  exact flatMapDigit_inj h

def pairBits (p : Code × ℕ) : List Bool := progBits p.1 ++ numberBits p.2

theorem pairPrim : Primrec pairBits :=
  Primrec.list_append.comp (progPrim.comp .fst) (numberPrim.comp .snd)

theorem pair_inj : Function.Injective pairBits := by
  rintro ⟨c,n⟩ ⟨d,m⟩ h
  obtain ⟨e,f⟩ := progPrefix c d _ _ h
  exact Prod.ext e (number_inj f)

def pairEncoding : (Code × ℕ) ↪ List Bool := ⟨pairBits,pair_inj⟩

def binaryHALT (x : List Bool) : Prop := ∃ p : Code × ℕ, pairBits p = x ∧ (p.1.eval p.2).Dom

theorem binaryHALT_re : REPred binaryHALT :=
  HaltingLCS.GenericWire.rePred_image pairEncoding pairPrim.to_comp
    (Code.eval_part.comp Computable.fst Computable.snd).dom_re

theorem exact_at (p : Code × ℕ) : binaryHALT (pairBits p) ↔ (p.1.eval p.2).Dom := by
  constructor
  · rintro ⟨q,h,hq⟩
    exact pair_inj h ▸ hq
  · exact fun h => ⟨p,rfl,h⟩

theorem malformed (x : List Bool) (h : x ∉ Set.range pairBits) : ¬ binaryHALT x :=
  fun ⟨p,hp,_⟩ => h ⟨p,hp⟩

end HaltingLCS.NativeRevisionProgramSyntax

#print axioms HaltingLCS.NativeRevisionProgramSyntax.binaryHALT_re
#print axioms HaltingLCS.NativeRevisionProgramSyntax.exact_at
#print axioms HaltingLCS.NativeRevisionProgramSyntax.malformed
