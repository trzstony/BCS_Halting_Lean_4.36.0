import Papers.LowTotalDegree.BCSHalting.TilingRelators
import Mathlib.Tactic

/-! Quadratic marked presentation, ported from Xingjian Zhang's December 28
conditional source (the local algebraic proof itself has no external inputs).
The previous native emitter's degree-eight presentation is retained.
This file establishes exact assignment equivalence including zero marker. -/

noncomputable section
namespace HaltingLCS.NativeQuadratic
open Finset
set_option maxHeartbeats 2400000
namespace Tiles


/-- Each specified inverse uses a separate letter. -/
inductive Letter (ι : Type)
  | e | v | u (i : ι) | q (i : ι)
  | s (j : Bool) | si (j : Bool)
  | t (j : Bool) | ti (j : Bool)
  deriving Fintype

/-- Equation indices. The two conditional equations are zero for pairs
not subject to that constraint. This allows a fixed finite index type. -/
inductive Index (ι : Type)
  | ee | vc | uc (i : ι) | sc (j : Bool) | sic (j : Bool)
  | sl (j : Bool) | sr (j : Bool) | ss
  | tl (j : Bool) | tr (j : Bool) | tt
  | te (j : Bool) | ts (j k : Bool) | tsi (j k : Bool)
  | tu (j : Bool) (i : ι) | tv (j : Bool)
  | qq (i : ι) | orth (i k : ι) | total
  | qe (i : ι) | qv (i : ι) | qu (i k : ι)
  | qs (i : ι) (j : Bool) | qsi (i : ι) (j : Bool)
  | uv (i : ι) | forbidden (j : Bool) (i k : ι)
  deriving Fintype

variable {ι : Type} [Fintype ι] {R : Type} [Ring R]

open Classical in
/-- Evaluate the relation polynomials at any assignment to the letters. -/
def formula (x : Letter ι → R) (ban : Bool → ι → ι → Prop) : Index ι → R
  | .ee => x .e * x .e - x .e
  | .vc => x .v - (1 - x .e) * x .v * x .e
  | .uc i => x (.u i) - x .e * x (.u i) * (1 - x .e)
  | .sc j => x (.s j) - (1 - x .e) * x (.s j) * (1 - x .e)
  | .sic j => x (.si j) - (1 - x .e) * x (.si j) * (1 - x .e)
  | .sl j => x (.si j) * x (.s j) - (1 - x .e)
  | .sr j => x (.s j) * x (.si j) - (1 - x .e)
  | .ss => x (.s false) * x (.s true) - x (.s true) * x (.s false)
  | .tl j => x (.ti j) * x (.t j) - 1
  | .tr j => x (.t j) * x (.ti j) - 1
  | .tt => x (.t false) * x (.t true) - x (.t true) * x (.t false)
  | .te j => x (.t j) * x .e * x (.ti j) - x .e
  | .ts j k => x (.t j) * x (.s k) * x (.ti j) - x (.s k)
  | .tsi j k => x (.t j) * x (.si k) * x (.ti j) - x (.si k)
  | .tu j i => x (.t j) * x (.u i) * x (.ti j) - x (.u i)
  | .tv j => x (.t j) * x .v * x (.ti j) - x (.s j) * x .v
  | .qq i => x (.q i) * x (.q i) - x (.q i)
  | .orth i k => if i ≠ k then x (.q i) * x (.q k) else 0
  | .total => (∑ i, x (.q i)) - 1
  | .qe i => x (.q i) * x .e - x .e * x (.q i)
  | .qv i => x (.q i) * x .v - x .v * x (.q i)
  | .qu i k => x (.q i) * x (.u k) - x (.u k) * x (.q i)
  | .qs i j => x (.q i) * x (.s j) - x (.s j) * x (.q i)
  | .qsi i j => x (.q i) * x (.si j) - x (.si j) * x (.q i)
  | .uv i => x .e * x (.q i) - x (.u i) * x .v
  | .forbidden j i k =>
      if ban j i k then (x .e * x (.q i)) * (x .e * (x (.t j) * x (.q k) * x (.ti j)))
      else 0

def distinguished (x : Letter ι → R) (mark : Finset ι) : R :=
  ∑ i ∈ mark, x .e * x (.q i)


end Tiles

inductive Letter (ι : Type)
  | old (l : Tiles.Letter ι) | a (j : Bool) | p (i : ι) | h (i : ι) (j : Bool)
  deriving Fintype
inductive Extra (ι : Type)
  | vRight | uRight (i : ι) | sRight (j : Bool) | siRight (j : Bool)
  | aDef (j : Bool) | pDef (i : ι) | hDef (i : ι) (j : Bool)
  deriving Fintype
abbrev Index (ι : Type) := Tiles.Index ι ⊕ Extra ι
variable {ι : Type} [Fintype ι] {R : Type} [Ring R]
local notation "L" => Letter.old
abbrev restrict (x : Letter ι → R) : Tiles.Letter ι → R := x ∘ L

open Classical in
def formula (x : Letter ι → R) (ban : Bool → ι → ι → Prop) : Index ι → R
  | .inl (.ee) => let y := restrict x; y .e * y .e - y .e
  | .inl (.vc) => let y := restrict x; y .v - (1 - y .e) * y .v
  | .inl (.uc i) => let y := restrict x; y (.u i) - y .e * y (.u i)
  | .inl (.sc j) => let y := restrict x; y (.s j) - (1-y .e)*y (.s j)
  | .inl (.sic j) => let y := restrict x; y (.si j) - (1-y .e)*y (.si j)
  | .inl (.sl j) => let y := restrict x; y (.si j) * y (.s j) - (1 - y .e)
  | .inl (.sr j) => let y := restrict x; y (.s j) * y (.si j) - (1 - y .e)
  | .inl (.ss) => let y := restrict x; y (.s false) * y (.s true) - y (.s true) * y (.s false)
  | .inl (.tl j) => let y := restrict x; y (.ti j) * y (.t j) - 1
  | .inl (.tr j) => let y := restrict x; y (.t j) * y (.ti j) - 1
  | .inl (.tt) => let y := restrict x; y (.t false) * y (.t true) - y (.t true) * y (.t false)
  | .inl (.te j) => let y := restrict x; y (.t j)*y .e-y .e*y (.t j)
  | .inl (.ts j k) => let y := restrict x; y (.t j)*y (.s k)-y (.s k)*y (.t j)
  | .inl (.tsi j k) => let y := restrict x; y (.t j)*y (.si k)-y (.si k)*y (.t j)
  | .inl (.tu j i) => let y := restrict x; y (.t j)*y (.u i)-y (.u i)*y (.t j)
  | .inl (.tv j) => let y := restrict x; y (.t j)*y .v-x (.a j)*y (.t j)
  | .inl (.qq i) => let y := restrict x; y (.q i) * y (.q i) - y (.q i)
  | .inl (.orth i k) => let y := restrict x; if i ≠ k then y (.q i) * y (.q k) else 0
  | .inl (.total) => let y := restrict x; (∑ i, y (.q i)) - 1
  | .inl (.qe i) => let y := restrict x; y (.q i) * y .e - y .e * y (.q i)
  | .inl (.qv i) => let y := restrict x; y (.q i) * y .v - y .v * y (.q i)
  | .inl (.qu i k) => let y := restrict x; y (.q i) * y (.u k) - y (.u k) * y (.q i)
  | .inl (.qs i j) => let y := restrict x; y (.q i) * y (.s j) - y (.s j) * y (.q i)
  | .inl (.qsi i j) => let y := restrict x; y (.q i) * y (.si j) - y (.si j) * y (.q i)
  | .inl (.uv i) => let y := restrict x; x (.p i)-y (.u i)*y .v
  | .inl (.forbidden j i k) => let y := restrict x; if ban j i k then x (.h i j)*y (.q k) else 0
  | .inr .vRight => x (L .v) - x (L .v)*x (L .e)
  | .inr (.uRight i) => x (L (.u i)) - x (L (.u i))*(1-x (L .e))
  | .inr (.sRight j) => x (L (.s j)) - x (L (.s j))*(1-x (L .e))
  | .inr (.siRight j) => x (L (.si j)) - x (L (.si j))*(1-x (L .e))
  | .inr (.aDef j) => x (.a j) - x (L (.s j))*x (L .v)
  | .inr (.pDef i) => x (.p i) - x (L .e)*x (L (.q i))
  | .inr (.hDef i j) => x (.h i j) - x (.p i)*x (L (.t j))

def distinguished (x : Letter ι → R) (mark : Finset ι) : R :=
  ∑ i∈mark,x (.p i)

theorem old_relations (x : Letter ι → R) (ban : Bool → ι → ι → Prop)
    (hx : ∀ i, formula x ban i=0) :
    ∀ i, Tiles.formula (restrict x) ban i=0 := by
  let y := restrict x
  have inv (j : Bool) : y (.t j)*y (.ti j)=1 := sub_eq_zero.mp (hx (.inl (.tr j)))
  have P (i : ι) : x (.p i)=y .e*y (.q i) := sub_eq_zero.mp (hx (.inr (.pDef i)))
  have A (j : Bool) : x (.a j)=y (.s j)*y .v := sub_eq_zero.mp (hx (.inr (.aDef j)))
  have H (i : ι) (j : Bool) : x (.h i j)=x (.p i)*y (.t j) :=
    sub_eq_zero.mp (hx (.inr (.hDef i j)))
  have conj (j : Bool) (a b : R) (h : y (.t j)*a=b*y (.t j)) :
      y (.t j)*a*y (.ti j)=b := by rw [h,mul_assoc,inv,mul_one]
  intro i
  cases i with
  | vc =>
    have Lv : y .v = (1-y .e)*y .v := sub_eq_zero.mp (hx (.inl .vc))
    change y .v - (1-y .e)*y .v*y .e=0
    rw [←Lv]; exact hx (.inr .vRight)
  | uc i =>
    have Hl := sub_eq_zero.mp (hx (.inl (.uc i)))
    change y (.u i) - y .e*y (.u i)*(1-y .e)=0
    rw [← Hl]; exact hx (.inr (.uRight i))
  | sc j =>
    have Hl := sub_eq_zero.mp (hx (.inl (.sc j)))
    change y (.s j) - (1-y .e)*y (.s j)*(1-y .e)=0
    rw [← Hl]; exact hx (.inr (.sRight j))
  | sic j =>
    have Hl := sub_eq_zero.mp (hx (.inl (.sic j)))
    change y (.si j) - (1-y .e)*y (.si j)*(1-y .e)=0
    rw [← Hl]; exact hx (.inr (.siRight j))
  | te j => exact sub_eq_zero.mpr (conj j _ _ (sub_eq_zero.mp (hx (.inl (.te j)))))
  | ts j k => exact sub_eq_zero.mpr (conj j _ _ (sub_eq_zero.mp (hx (.inl (.ts j k)))))
  | tsi j k => exact sub_eq_zero.mpr (conj j _ _ (sub_eq_zero.mp (hx (.inl (.tsi j k)))))
  | tu j i => exact sub_eq_zero.mpr (conj j _ _ (sub_eq_zero.mp (hx (.inl (.tu j i)))))
  | tv j =>
    exact sub_eq_zero.mpr (conj j _ _ ((sub_eq_zero.mp (hx (.inl (.tv j)))).trans
      (congrArg (fun a => a*y (.t j)) (A j))))
  | uv i =>
    change y .e*y (.q i)-y (.u i)*y .v=0
    rw [←P]; exact hx (.inl (.uv i))
  | forbidden j i k =>
    rw [Tiles.formula]
    split_ifs with h
    · have hq : y (.q i)*y .e=y .e*y (.q i) := sub_eq_zero.mp (hx (.inl (.qe i)))
      have he : y .e*y .e=y .e := sub_eq_zero.mp (hx (.inl .ee))
      have K : (y .e*y (.q i))*y .e=y .e*y (.q i) := by
        rw [mul_assoc,hq,←mul_assoc,he]
      have Z : x (.h i j)*y (.q k)=0 := by simpa only [formula,h,ite_true] using hx (.inl (.forbidden j i k))
      change (y .e*y (.q i))*(y .e*(y (.t j)*y (.q k)*y (.ti j)))=0
      rw [←mul_assoc,K,←mul_assoc,←mul_assoc,←P,←H,Z,zero_mul]
    · rfl
  | ee => exact hx (.inl (.ee))
  | sl j => exact hx (.inl (.sl j))
  | sr j => exact hx (.inl (.sr j))
  | ss => exact hx (.inl (.ss))
  | tl j => exact hx (.inl (.tl j))
  | tr j => exact hx (.inl (.tr j))
  | tt => exact hx (.inl (.tt))
  | qq i => exact hx (.inl (.qq i))
  | orth i k => exact hx (.inl (.orth i k))
  | total => exact hx (.inl (.total))
  | qe i => exact hx (.inl (.qe i))
  | qv i => exact hx (.inl (.qv i))
  | qu i k => exact hx (.inl (.qu i k))
  | qs i j => exact hx (.inl (.qs i j))
  | qsi i j => exact hx (.inl (.qsi i j))

theorem marked_agrees (x : Letter ι → R) (mark : Finset ι) (ban : Bool → ι → ι → Prop)
    (hx : ∀ i,formula x ban i=0) :
    distinguished x mark=Tiles.distinguished (restrict x) mark := by
  apply Finset.sum_congr rfl
  intro i _
  exact sub_eq_zero.mp (hx (.inr (.pDef i)))

def augment (x : Tiles.Letter ι → R) : Letter ι → R
  | .old z => x z
  | .a j => x (.s j) * x .v
  | .p i => x .e * x (.q i)
  | .h i j => x .e * x (.q i) * x (.t j)

theorem recover (y : Letter ι → R) (ban : Bool → ι → ι → Prop)
    (hy : ∀ i, formula y ban i = 0) : y = augment (restrict y) := by
  funext z
  cases z with
  | old => rfl
  | a j => exact sub_eq_zero.mp (hy (.inr (.aDef j)))
  | p i => exact sub_eq_zero.mp (hy (.inr (.pDef i)))
  | h i j =>
    have hp : y (.p i) = y (.old .e) * y (.old (.q i)) := sub_eq_zero.mp (hy (.inr (.pDef i)))
    have hh : y (.h i j) = y (.p i) * y (.old (.t j)) := sub_eq_zero.mp (hy (.inr (.hDef i j)))
    rw [hh,hp]
    rfl

private theorem support {a b x : R} (ha : a*a=a) (hb : b*b=b)
    (hx : x=a*x*b) : a*x=x ∧ x*b=x := by
  constructor
  · calc
      a*x=a*(a*x*b) := congrArg (a*·) hx
      _=a*x*b := by rw [←mul_assoc,←mul_assoc,ha]
      _=x := hx.symm
  · calc
      x*b=(a*x*b)*b := congrArg (·*b) hx
      _=a*x*b := by rw [mul_assoc,hb]
      _=x := hx.symm


theorem augment_valid (x : Tiles.Letter ι → R) (ban : Bool → ι → ι → Prop)
    (hx : ∀ i, Tiles.formula x ban i = 0) : ∀ i, formula (augment x) ban i = 0 := by
  have e : x .e * x .e = x .e := sub_eq_zero.mp (hx .ee)
  have b : (1-x .e)*(1-x .e) = 1-x .e := by
    rw [sub_mul,one_mul,mul_sub,mul_one,e,sub_self,sub_zero]
  have V := support b e (x := x .v) (sub_eq_zero.mp (hx .vc))
  have U (i : ι) := support e b (x := x (.u i)) (sub_eq_zero.mp (hx (.uc i)))
  have S (j : Bool) := support b b (x := x (.s j)) (sub_eq_zero.mp (hx (.sc j)))
  have S' (j : Bool) := support b b (x := x (.si j)) (sub_eq_zero.mp (hx (.sic j)))
  have inv (j : Bool) : x (.ti j)*x (.t j)=1 := sub_eq_zero.mp (hx (.tl j))
  have C (j : Bool) (a z : R) (h : x (.t j)*a*x (.ti j)=z) :
      x (.t j)*a=z*x (.t j) := by rw [←h,mul_assoc,inv,mul_one]
  rintro (i|i)
  · cases i with
    | vc => exact sub_eq_zero.mpr V.1.symm
    | uc i => exact sub_eq_zero.mpr (U i).1.symm
    | sc j => exact sub_eq_zero.mpr (S j).1.symm
    | sic j => exact sub_eq_zero.mpr (S' j).1.symm
    | te j => exact sub_eq_zero.mpr (C j _ _ (sub_eq_zero.mp (hx (.te j))))
    | ts j k => exact sub_eq_zero.mpr (C j _ _ (sub_eq_zero.mp (hx (.ts j k))))
    | tsi j k => exact sub_eq_zero.mpr (C j _ _ (sub_eq_zero.mp (hx (.tsi j k))))
    | tu j i => exact sub_eq_zero.mpr (C j _ _ (sub_eq_zero.mp (hx (.tu j i))))
    | tv j => exact sub_eq_zero.mpr (C j _ _ (sub_eq_zero.mp (hx (.tv j))))
    | forbidden j i k =>
      classical
      rw [formula]
      split_ifs with bad
      · change x .e*x (.q i)*x (.t j)*x (.q k) = 0
        have h := hx (.forbidden j i k)
        rw [Tiles.formula,ite_eq_left bad] at h
        have comm : x (.q i)*x .e = x .e*x (.q i) := sub_eq_zero.mp (hx (.qe i))
        have h' : x .e*x (.q i)*x .e = x .e*x (.q i) := by
          rw [mul_assoc,comm,←mul_assoc,e]
        rw [←mul_assoc,h',←mul_assoc,←mul_assoc] at h
        exact calc
          _ = x .e*x (.q i)*x (.t j)*x (.q k)*(x (.ti j)*x (.t j)) := by rw [inv,mul_one]
          _ = 0 := by rw [←mul_assoc,h,zero_mul]
      · rfl
    | ee => exact hx (.ee)
    | sl j => exact hx (.sl j)
    | sr j => exact hx (.sr j)
    | ss => exact hx (.ss)
    | tl j => exact hx (.tl j)
    | tr j => exact hx (.tr j)
    | tt => exact hx (.tt)
    | qq i => exact hx (.qq i)
    | orth i k => exact hx (.orth i k)
    | total => exact hx (.total)
    | qe i => exact hx (.qe i)
    | qv i => exact hx (.qv i)
    | qu i k => exact hx (.qu i k)
    | qs i j => exact hx (.qs i j)
    | qsi i j => exact hx (.qsi i j)
    | uv i => exact hx (.uv i)
  · cases i with
    | vRight => exact sub_eq_zero.mpr V.2.symm
    | uRight i => exact sub_eq_zero.mpr (U i).2.symm
    | sRight j => exact sub_eq_zero.mpr (S j).2.symm
    | siRight j => exact sub_eq_zero.mpr (S' j).2.symm
    | _ => exact sub_self _


theorem unique_extension (x : Tiles.Letter ι → R) (ban : Bool → ι → ι → Prop) :
    (∀ i, Tiles.formula x ban i = 0) ↔
    ∃! y : Letter ι → R, restrict y = x ∧ (∀ i, formula y ban i = 0) ∧
      ∀ mark, distinguished y mark = Tiles.distinguished x mark := by
  constructor
  · intro h
    refine ⟨augment x,⟨rfl,augment_valid x ban h,fun _ => rfl⟩,?_⟩
    rintro y ⟨hy,hh,_⟩
    exact (recover y ban hh).trans (congrArg augment hy)
  · rintro ⟨y,⟨rfl,hy,_⟩,_⟩
    exact old_relations y ban hy





#print axioms recover
#print axioms augment_valid
#print axioms unique_extension
#print axioms marked_agrees
end HaltingLCS.NativeQuadratic
