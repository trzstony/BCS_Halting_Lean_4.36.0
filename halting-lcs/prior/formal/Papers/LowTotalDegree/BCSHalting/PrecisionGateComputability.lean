module

public import Papers.LowTotalDegree.BCSHalting.PrecisionGateLists
public import Papers.LowTotalDegree.BCSHalting.PrimitiveMatrixWord
import Mathlib.Tactic

/-! Primitive recursion for normalized finite F₂ data and the finite
bounded-depth closure of already evaluated circuit gates. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionGateComputability

open Primrec PrecisionGateLists PrimitiveFreePolynomial ExecutableFreePolynomial
open FourRelatorCompiler (Generator)

theorem filter_rec {A B : Type} [Primcodable A] [Primcodable B]
    (f : A → List B) (p : A → B → Bool) (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  let step := fun (a : A) (b : B) (l : List B) => bif p a b then b :: l else l
  have hstep : Primrec₂ fun a (z : B × List B) => step a z.1 z.2 :=
    to₂ <| Primrec.cond (hp.comp fst (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)
  apply (list_foldr hf (const []) hstep).of_eq
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih =>
    change step a b (l.foldr (step a) []) = _
    rw [ih]
    cases he : p a b <;> simp [step, he]

private theorem mem_list_rec {B : Type} [Primcodable B] [DecidableEq B] :
    Primrec₂ fun (b : B) (l : List B) => decide (b ∈ l) := by
  have hp : Primrec₂ fun a : B × List B => fun v => decide (v = a.1) :=
    ((Primrec.eq.comp snd (fst.comp fst)).decide).to₂
  have h := list_any snd hp
  exact h.of_eq fun a => Bool.eq_iff_iff.mpr (by simp)

theorem dedup_rec {B : Type} [Primcodable B] [DecidableEq B] :
    Primrec (@List.dedup B _) := by
  let step := fun (b : B) (s : List B) => if b ∈ s then s else b :: s
  let Z := List B × (B × List B)
  have ha : Primrec fun z : Z => z.2.1 := fst.comp snd
  have hb : Primrec fun z : Z => z.2.2 := snd.comp snd
  have hmem : Primrec fun z : Z => decide (z.2.1 ∈ z.2.2) :=
    (mem_list_rec (B := B)).comp ha hb
  have hv : Primrec fun z : Z => step z.2.1 z.2.2 :=
    (Primrec.cond hmem hb (list_cons.comp ha hb)).of_eq fun z => by simp [step]
  have hs : Primrec₂ fun (_ : List B) (z : B × List B) => step z.1 z.2 := hv.to₂
  apply (list_foldr .id (const []) hs).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    change step b (l.foldr step []) = _
    change l.foldr step [] = l.dedup at ih
    rw [ih]
    by_cases hm : b ∈ l
    · rw [List.dedup_cons_of_mem hm]
      simp [step, hm]
    · rw [List.dedup_cons_of_notMem hm]
      simp [step, hm]

private theorem odd_support (w : List Generator) (p : P) :
    odd w p = true ↔ w ∈ support p := by
  induction p with
  | nil => simp [odd, support]
  | cons v p ih =>
    change (if v = w then !(odd w p) else odd w p) = true ↔ w ∈ support (v :: p)
    by_cases h : v = w
    · subst v
      by_cases hm : w ∈ support p
      · simp [support, hm, ih.mpr hm]
      · have hb := Bool.eq_false_iff.mpr (fun ht => hm (ih.mp ht))
        simp [support, hm, hb]
    · by_cases hv : v ∈ support p <;> simp [support, h, Ne.symm h, ih, hv]

private theorem odd_rec : Primrec₂ (odd (Γ := Generator)) := by
  have h : Primrec fun a : (List Generator × P) × (List Generator × Bool) =>
      if a.2.1 = a.1.1 then !a.2.2 else a.2.2 :=
    Primrec.ite (Primrec.eq.comp (fst.comp snd) (fst.comp fst))
      (Primrec.not.comp (snd.comp snd)) (snd.comp snd)
  exact list_foldr snd (const false) h.to₂

theorem normalize_rec : Primrec normalize := by
  have hp : Primrec₂ fun a : P => fun w => odd w a :=
    (odd_rec.comp snd fst).to₂
  apply (filter_rec _ _ dedup_rec hp).of_eq
  intro p
  have h w : odd w p = decide (w ∈ support p) :=
    Bool.eq_iff_iff.mpr (by rw [odd_support, decide_eq_true_eq])
  simp only [PrecisionGateLists.normalize, h]

theorem plus_rec : Primrec₂ plus := normalize_rec.comp₂ list_append

theorem times_rec : Primrec₂ times := normalize_rec.comp₂ product_rec

theorem oneLevel_rec : Primrec oneLevel := by
  have hm : Primrec₂ fun a : List P × P => fun b : P => [plus a.2 b, times a.2 b] :=
    to₂ <| list_cons.comp (plus_rec.comp (snd.comp fst) snd) <|
      list_cons.comp (times_rec.comp (snd.comp fst) snd) (const [])
  exact list_append.comp .id (list_flatMap .id (list_flatMap fst hm).to₂)

theorem depthClosure_rec : Primrec₂ depthClosure := by
  have hs : Primrec₂ fun (_ : List P) (a : ℕ × List P) => oneLevel a.2 :=
    (oneLevel_rec.comp (snd.comp snd)).to₂
  refine (nat_rec .id hs).of_eq fun D k => ?_
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg oneLevel ih

end Papers.LowTotalDegree.BCSHalting.PrecisionGateComputability
