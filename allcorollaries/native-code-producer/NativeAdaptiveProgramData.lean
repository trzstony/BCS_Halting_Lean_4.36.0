import NativeAdaptiveSparseEncoding

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

open Primrec

abbrev ProgramData := ℕ × ℕ × ℕ × ℕ × ℕ × List RawPath

def maxTag (l : RawPath) : ℕ := l.foldl (fun m s => max m s.1) 0

theorem maxTag_rec : Primrec maxTag :=
  list_foldl Primrec.id (const 0)
    ((nat_max.comp (fst.comp snd) (fst.comp (snd.comp snd))).to₂)

def countTags (paths : List RawPath) : ℕ :=
  1 + paths.foldl (fun m p => max m (maxTag p)) 0

theorem countTags_rec : Primrec countTags :=
  nat_add.comp (const 1)
    (list_foldl Primrec.id (const 0)
      ((nat_max.comp (fst.comp snd) (maxTag_rec.comp (snd.comp snd))).to₂))

private theorem foldMax_ge_init {α : Type} (f : α → ℕ) (l : List α) (m : ℕ) :
    m ≤ l.foldl (fun m a => max m (f a)) m := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons a l ih => exact (le_max_left _ _).trans (ih _)

private theorem foldMax_ge_mem {α : Type} (f : α → ℕ) (l : List α)
    (m : ℕ) (a : α) (ha : a ∈ l) :
    f a ≤ l.foldl (fun m a => max m (f a)) m := by
  induction l generalizing m with
  | nil => simp at ha
  | cons j l ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst j
      exact (le_max_right _ _).trans (foldMax_ge_init f l _)
    · exact ih _ h

theorem tag_lt_count {paths : List RawPath} {p : RawPath} {s : RawStep}
    (hp : p ∈ paths) (hs : s ∈ p) : s.1 < countTags paths := by
  have ha := foldMax_ge_mem Prod.fst p 0 s hs
  have hb := foldMax_ge_mem maxTag paths 0 p hp
  exact Nat.lt_of_le_of_lt (ha.trans hb) (by simp [countTags])

def Verifier.programData (V : Verifier) (p : Input × ℕ) : ProgramData :=
  let paths := V.rawPaths p
  (p.2 ^ V.provers p.1, p.2, countTags paths, V.seedCount p.1, V.rounds p.1, paths)

theorem Verifier.programData_comp (V : Verifier) : Computable V.programData := by
  let T := Input × ℕ
  have hd : Computable (fun p : T => p.2 ^ V.provers p.1) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp Computable.snd
      (V.provers_comp.comp Computable.fst)
  exact hd.pair (Computable.snd.pair
    ((countTags_rec.to_comp.comp V.rawPaths_comp).pair
      ((V.seedCount_comp.comp Computable.fst).pair
        ((V.rounds_comp.comp Computable.fst).pair V.rawPaths_comp))))

theorem Verifier.path_length (V : Verifier) (p : Prefix) :
    (V.path p).length = p.2.2.length := by
  simp [Verifier.path]

theorem Verifier.acceptedPaths_length (V : Verifier) (w : Input)
    (l : List Event) (hl : l ∈ V.acceptedPaths w) : l.length = V.rounds w := by
  unfold Verifier.acceptedPaths at hl
  obtain ⟨p,hp,hl⟩ := List.mem_flatten.mp hl
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  unfold Verifier.acceptedForSeed at hl
  obtain ⟨a,ha,hl⟩ := List.mem_flatMap.mp hl
  by_cases h : V.accept (w,s,a)
  · simp only [h,ite_true,List.mem_singleton] at hl
    rw [hl,Verifier.path_length]
    exact (tuples_mem.mp ha).1
  · simp [h] at hl

theorem Verifier.rawPaths_length (V : Verifier) (p : Input × ℕ)
    (l : RawPath) (hl : l ∈ V.rawPaths p) : l.length = V.rounds p.1 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  simpa [Verifier.pathCode] using V.acceptedPaths_length p.1 a ha

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.Verifier.programData_comp
#print axioms HaltingLCS.NativeAdaptiveTranscript.Verifier.rawPaths_length
