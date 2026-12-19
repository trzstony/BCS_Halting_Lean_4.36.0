module

public import Papers.LowTotalDegree.BCSHalting.BaseCertificateSearch
public import Mathlib.Computability.RE
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Arithmetic on the actual free-group word and normal-closure certificate
codes. It does not change the minimum accepted certificate index. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseCertificateComputability

open Primrec BaseNormalClosureCertificate

abbrev Word (V : Type) := List (V × Bool)

variable {A V C : Type} [Primcodable A] [Primcodable V] [Primcodable C] [DecidableEq V]

private def step (x : V × Bool) (u : Word V) : Word V :=
  List.casesOn u [x] fun y v =>
    if x.1 = y.1 ∧ x.2 = !y.2 then v else x :: y :: v

private theorem step_rec : Primrec₂ (step (V := V)) := by
  let hi : Primrec (fun z : (V × Bool) × Word V => [z.1]) :=
    list_cons.comp fst (const [])
  let R := ((V × Bool) × Word V) × ((V × Bool) × Word V)
  have hx : Primrec fun z : R => z.1.1 := fst.comp fst
  have hy : Primrec fun z : R => z.2.1 := fst.comp snd
  have hv : Primrec fun z : R => z.2.2 := snd.comp snd
  have hStep : Primrec fun z : R => if z.1.1.1 = z.2.1.1 ∧ z.1.1.2 = !z.2.1.2
      then z.2.2 else z.1.1 :: z.2.1 :: z.2.2 :=
    Primrec.ite ((Primrec.eq.comp (fst.comp hx) (fst.comp hy)).and
      (Primrec.eq.comp (snd.comp hx) (Primrec.not.comp (snd.comp hy)))) hv
      (list_cons.comp hx (list_cons.comp hy hv))
  exact list_casesOn snd hi hStep.to₂

theorem reduce_rec : Primrec (FreeGroup.reduce (α := V)) := by
  apply (list_foldr .id (const []) (step_rec.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
  intro L
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change step x (xs.foldr step []) = FreeGroup.reduce (x :: xs)
    change xs.foldr step [] = FreeGroup.reduce xs at ih
    rw [ih, FreeGroup.reduce.cons]
    rfl

omit [DecidableEq V] in
theorem invRev_rec : Primrec (FreeGroup.invRev (α := V)) :=
  list_reverse.comp (list_map .id
    (((fst.comp snd).pair (Primrec.not.comp (snd.comp snd))).to₂))

theorem freeEq_rec : Primrec₂ fun (s t : Word V) => decide (FreeGroup.mk s = FreeGroup.mk t) := by
  refine ((Primrec.eq.comp (reduce_rec.comp fst) (reduce_rec.comp snd)).decide).of_eq ?_
  intro z
  simp only [show FreeGroup.reduce z.1 = FreeGroup.reduce z.2 ↔
    FreeGroup.mk z.1 = FreeGroup.mk z.2 from ⟨FreeGroup.reduce.exact, FreeGroup.reduce.sound⟩]

omit [DecidableEq V] in
def factor (R : C → Word V) (z : Word V × C × Bool) : Word V :=
  z.1 ++ (if z.2.2 then FreeGroup.invRev (R z.2.1) else R z.2.1) ++ FreeGroup.invRev z.1

omit [DecidableEq V] in
theorem factor_rec (R : A → C → Word V) (hR : Primrec₂ R) :
    Primrec₂ (fun a => factor (R a)) := by
  let Q := A × (Word V × C × Bool)
  have hG : Primrec fun z : Q => R z.1 z.2.2.1 := hR.comp fst (fst.comp (snd.comp snd))
  have hX : Primrec fun z : Q => z.2.1 := fst.comp snd
  have hB : Primrec fun z : Q => z.2.2.2 := snd.comp (snd.comp snd)
  have hS : Primrec fun z : Q => if z.2.2.2 then FreeGroup.invRev (R z.1 z.2.2.1)
      else R z.1 z.2.2.1 :=
    (Primrec.cond hB (invRev_rec.comp hG) hG).of_eq fun z => by
      cases z.2.2.2 <;> rfl
  exact list_append.comp (list_append.comp hX hS) (invRev_rec.comp hX)

omit [DecidableEq V] [Primcodable V] [Primcodable C] in
theorem mk_flatMap_factor (R : C → Word V) (L : RawCertificate V C) :
    FreeGroup.mk (L.flatMap (factor R)) = eval (fun i => FreeGroup.mk (R i)) L.interpret := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨w, i, b⟩
    simp only [List.flatMap_cons, ← FreeGroup.mul_mk, ih, RawCertificate.interpret, List.map_cons,
      eval, List.prod_cons]
    unfold factor Letter.eval
    cases b <;> simp [FreeGroup.inv_mk, ← FreeGroup.mul_mk, mul_assoc]

private def rawTest (R : C → Word V) (w : Word V) (k : ℕ) : Bool :=
  match Encodable.decode (α := RawCertificate V C) k with
  | some L => decide (FreeGroup.mk (L.flatMap (factor R)) = FreeGroup.mk w)
  | none => false

private theorem rawTest_exact (R : C → Word V) (w : Word V) (k : ℕ) :
    rawTest R w k = certificateAt (fun c => FreeGroup.mk (R c)) (FreeGroup.mk w) k := by
  unfold rawTest certificateAt
  cases Encodable.decode (α := RawCertificate V C) k <;> simp [mk_flatMap_factor]

theorem certAt_rec (R : A → C → Word V) (hR : Primrec₂ R)
    (w : A → Word V) (hw : Primrec w) :
    Primrec fun z : A × ℕ => certificateAt (fun c => FreeGroup.mk (R z.1 c))
      (FreeGroup.mk (w z.1)) z.2 := by
  have hFac : Primrec fun z : (A × ℕ) × RawCertificate V C =>
      z.2.flatMap (factor (R z.1.1)) :=
    list_flatMap snd ((factor_rec R hR).comp (fst.comp (fst.comp fst)) snd).to₂
  have hVal := freeEq_rec.comp hFac (hw.comp (fst.comp fst))
  have h : Primrec fun z : A × ℕ => rawTest (R z.1) (w z.1) z.2 :=
    (option_casesOn (Primrec.decode.comp snd) (const false) hVal.to₂).of_eq fun z => by
      unfold rawTest
      cases Encodable.decode (α := RawCertificate V C) z.2 <;> rfl
  exact h.of_eq fun z => rawTest_exact (R z.1) (w z.1) z.2

theorem certificateLength_computable (R : A → C → Word V) (hR : Primrec₂ R)
    (w : A → Word V) (hw : Primrec w)
    (hm : ∀ a, FreeGroup.mk (w a) ∈ Subgroup.normalClosure
      (Set.range fun c => FreeGroup.mk (R a c))) :
    Computable fun a =>
      (findCertificate (fun c => FreeGroup.mk (R a c)) (FreeGroup.mk (w a)) (hm a)).length := by
  let he := fun a => exists_certificateAt (fun c => FreeGroup.mk (R a c)) (hm a)
  have hfind : Computable fun a => Nat.find (he a) := by
    apply Computable.find
    exact ((certAt_rec R hR w hw).to_comp.of_eq fun _ => by simp).computablePred
  have hdec : Primrec fun k : ℕ =>
      ((Encodable.decode (α := RawCertificate V C) k).getD []).length :=
    list_length.comp (option_getD.comp Primrec.decode (const []))
  exact (hdec.to_comp.comp hfind).of_eq fun a => by
    simp only [findCertificate, RawCertificate.interpret, List.length_map]

end Papers.LowTotalDegree.BCSHalting.BaseCertificateComputability
