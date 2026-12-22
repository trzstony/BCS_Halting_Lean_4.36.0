import NativeAdaptiveTranscript
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

open Primrec

abbrev Sparse := List (List (Option (ℕ × ℕ)))
abbrev RawStep := ℕ × Sparse
abbrev RawPath := List RawStep
abbrev Geometry := ℕ × ℕ × ℕ × ℕ × ℕ -- local dimension, provers, message count, party, answer

def digit (d i p : ℕ) : ℕ := i / d^p % d

theorem digit_rec : Primrec (fun z : ℕ × ℕ × ℕ => digit z.1 z.2.1 z.2.2) :=
  nat_mod.comp (nat_div.comp (fst.comp snd)
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp fst (snd.comp snd))) fst

def globalDim (s : Geometry) := s.1 ^ s.2.1

theorem globalDim_rec : Primrec globalDim :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp fst (fst.comp snd)

def otherCoords (s : Geometry) (ij : ℕ × ℕ) : Bool :=
  ((List.range s.2.1).map fun q =>
    decide (q = s.2.2.2.1 ∨ digit s.1 ij.1 q = digit s.1 ij.2 q)).foldl Bool.and true

theorem otherCoords_rec : Primrec₂ otherCoords := by
  let T := Geometry × ℕ × ℕ
  let Q := T × ℕ
  have hdim : Primrec (fun p : Q => p.1.1.1) := fst.comp (fst.comp fst)
  have hparty : Primrec (fun p : Q => p.1.1.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  have hi : Primrec (fun p : Q => p.1.2.1) := fst.comp (snd.comp fst)
  have hj : Primrec (fun p : Q => p.1.2.2) := snd.comp (snd.comp fst)
  have hd0 := digit_rec.comp (hdim.pair (hi.pair snd))
  have hd1 := digit_rec.comp (hdim.pair (hj.pair snd))
  have ht : Primrec (fun p : Q =>
      decide (p.2 = p.1.1.2.2.2.1 ∨
        digit p.1.1.1 p.1.2.1 p.2 = digit p.1.1.1 p.1.2.2 p.2)) :=
    ((Primrec.eq.comp snd hparty).or (Primrec.eq.comp hd0 hd1)).decide
  have hlist := list_map (list_range.comp (fst.comp (snd.comp fst))) ht.to₂
  exact (list_foldl hlist (const true)
    ((Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂)).to₂

def select (s : Geometry) (ij : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let x := digit s.1 ij.1 s.2.2.2.1
  let y := digit s.1 ij.2 s.2.2.2.1
  if x % s.2.2.1 = s.2.2.2.2 ∧ otherCoords s ij = true then some (x,y) else none

theorem select_rec : Primrec₂ select := by
  let T := Geometry × ℕ × ℕ
  have hdim : Primrec (fun p : T => p.1.1) := fst.comp fst
  have hparty : Primrec (fun p : T => p.1.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have ha : Primrec (fun p : T => p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have hb : Primrec (fun p : T => p.1.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have hx := digit_rec.comp (hdim.pair ((fst.comp snd).pair hparty))
  have hy := digit_rec.comp (hdim.pair ((snd.comp snd).pair hparty))
  have htest : Primrec (fun p : T =>
      decide (digit p.1.1 p.2.1 p.1.2.2.2.1 % p.1.2.2.1 = p.1.2.2.2.2 ∧
      otherCoords p.1 p.2 = true)) :=
    ((Primrec.eq.comp (nat_mod.comp hx ha) hb).and
      (Primrec.eq.comp otherCoords_rec (const true))).decide
  exact ((Primrec.cond htest (option_some.comp (hx.pair hy)) (const none)).of_eq
    (g := fun p : T => select p.1 p.2) fun p => by
      unfold select
      dsimp only
      by_cases h : digit p.1.1 p.2.1 p.1.2.2.2.1 % p.1.2.2.1 = p.1.2.2.2.2 ∧ otherCoords p.1 p.2 = true <;> simp [h]).to₂

def sparse (s : Geometry) : Sparse :=
  (List.range (globalDim s)).map fun i =>
    (List.range (globalDim s)).map fun j => select s (i,j)

theorem sparse_rec : Primrec sparse :=
  list_map (list_range.comp globalDim_rec)
    ((list_map (list_range.comp (globalDim_rec.comp fst))
      (select_rec.comp (fst.comp fst) ((snd.comp fst).pair snd)).to₂).to₂)

namespace Verifier

def stepCode (V : Verifier) (p : Input × ℕ) (e : Event) : RawStep :=
  (e.1,sparse (p.2,V.provers p.1,V.answerCount p.1,e.2.1,e.2.2))

theorem stepCode_comp (V : Verifier) : Computable₂ (V.stepCode) := by
  let T := (Input × ℕ) × Event
  have hp : Computable (fun p : T => p.1.1) := Computable.fst.comp Computable.fst
  have hd : Computable (fun p : T => p.1.2) := Computable.snd.comp Computable.fst
  have ht : Computable (fun p : T => p.2.1) := Computable.fst.comp Computable.snd
  have hwho : Computable (fun p : T => p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ha : Computable (fun p : T => p.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact (ht.pair (sparse_rec.to_comp.comp
    (hd.pair ((V.provers_comp.comp hp).pair ((V.answerCount_comp.comp hp).pair (hwho.pair ha)))))).to₂

def pathCode (V : Verifier) (p : Input × ℕ) (l : List Event) : RawPath :=
  l.map (V.stepCode p)

theorem pathCode_comp (V : Verifier) : Computable₂ V.pathCode :=
  (ComputableList.map Computable.snd (V.stepCode_comp.comp
    (Computable.fst.comp Computable.fst) Computable.snd).to₂).to₂

def rawPaths (V : Verifier) (p : Input × ℕ) : List RawPath :=
  (V.acceptedPaths p.1).map (V.pathCode p)

theorem rawPaths_comp (V : Verifier) : Computable V.rawPaths :=
  ComputableList.map (V.acceptedPaths_comp.comp Computable.fst) (V.pathCode_comp)

end Verifier

theorem otherCoords_spec (s : Geometry) (ij : ℕ × ℕ) :
    otherCoords s ij = true ↔ ∀ q < s.2.1, q ≠ s.2.2.2.1 →
      digit s.1 ij.1 q = digit s.1 ij.2 q := by
  have aux (l : List ℕ) (init : Bool) :
      (l.map fun q => decide (q = s.2.2.2.1 ∨ digit s.1 ij.1 q = digit s.1 ij.2 q)).foldl Bool.and init =
      true ↔ init = true ∧ ∀ q ∈ l, q ≠ s.2.2.2.1 → digit s.1 ij.1 q = digit s.1 ij.2 q := by
    induction l generalizing init with
    | nil => simp
    | cons q l ih =>
      rw [List.map_cons,List.foldl_cons,ih]
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.mem_cons]
      constructor
      · rintro ⟨⟨h0,hq⟩,hl⟩
        refine ⟨h0, ?_⟩
        intro j hj hne
        rcases hj with rfl | hj
        · exact hq.resolve_left hne
        · exact hl j hj hne
      · rintro ⟨hi,ha⟩
        refine ⟨⟨hi,?_⟩,fun q hq => ha q (.inr hq)⟩
        by_cases h : q = s.2.2.2.1
        · exact Or.inl h
        · exact Or.inr (ha q (.inl rfl) h)
  simpa [otherCoords] using aux (List.range s.2.1) true

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.Verifier.rawPaths_comp
#print axioms HaltingLCS.NativeAdaptiveTranscript.otherCoords_spec
