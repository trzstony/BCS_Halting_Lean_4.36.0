import NativeGridResidual
import ExplicitCompiler
import Mathlib.Computability.RE

set_option autoImplicit false
set_option linter.unusedTactic false

namespace HaltingLCS.NativeGridFeasibility
open HaltingLCS.ExplicitCompiler Primrec

theorem tuples_rec : Primrec₂ tuples := by
  have hmap : Primrec₂ (fun (q : (ℕ × (ℕ × List (List ℕ)))) (i : ℕ) =>
      q.2.2.map (i :: ·)) :=
    (list_map (snd.comp (snd.comp fst))
      ((list_cons.comp (snd.comp fst) snd).to₂)).to₂
  exact (Primrec.nat_rec (const ([[]] : List (List ℕ)))
    (list_flatMap (list_range.comp fst) hmap).to₂).of_eq fun m d => by
      induction d with
      | zero => rfl
      | succ d ih =>
        change (List.range m).flatMap (fun i => (_ : List (List ℕ)).map (i :: ·)) = tuples m (d+1)
        rw [ih]
        rfl

def gridTest (b : ℕ → List ℕ → Bool) (d n : ℕ) : Bool :=
  (tuples (n+1) d).any (b n)

theorem gridTest_rec {b : ℕ → List ℕ → Bool} (hb : Primrec₂ b) :
    Primrec₂ (gridTest b) := by
  have ht : Primrec (fun p : ℕ × ℕ => tuples (p.2+1) p.1) :=
    tuples_rec.comp (succ.comp snd) fst
  have hm := list_map ht (hb.comp (snd.comp fst) snd).to₂
  exact ((list_foldl hm (const false)
    ((Primrec.or.comp (fst.comp snd) (snd.comp snd)).to₂)).of_eq fun p => by
      change _ = gridTest b p.1 p.2
      unfold gridTest
      generalize tuples (p.2 + 1) p.1 = l
      have aux (c : Bool) : (l.map (b p.2)).foldl Bool.or c = (c || l.any (b p.2)) := by
        induction l generalizing c with
        | nil => simp
        | cons a l ih => simp [ih, Bool.or_assoc]
      simpa using aux false).to₂

theorem gridTest_iff {b : ℕ → List ℕ → Bool} {d n : ℕ} :
    gridTest b d n = true ↔ ∃ v : Fin d → Fin (n+1),
      b n (List.ofFn fun i => (v i).val) = true := by
  rw [gridTest, List.any_eq_true]
  constructor
  · rintro ⟨l,hl,hb⟩
    obtain ⟨hlen, hlt⟩ := mem_tuples_iff.mp hl
    let v (i : Fin d) : Fin (n+1) :=
      ⟨l[i.val]'(hlen ▸ i.isLt), hlt _ (List.getElem_mem _)⟩
    refine ⟨v, ?_⟩
    have he : List.ofFn (fun i => (v i).val) = l := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi hj
        simp [v]
    rwa [he]
  · rintro ⟨v,hv⟩
    refine ⟨_, mem_tuples_iff.mpr ⟨by simp, ?_⟩, hv⟩
    intro k hk
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
    exact (v i).isLt

end HaltingLCS.NativeGridFeasibility
