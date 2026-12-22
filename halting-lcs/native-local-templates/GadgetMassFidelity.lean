import GadgetSignedCompiler

/-! Literal rational weights and occurrence concatenation of the executable
gadget list. Written without reduction of fractions or a common denominator. -/
set_option autoImplicit false

namespace HaltingLCS.NativeLocalTemplates

open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (Word Letter)

def ratMass (u : Weight) : ℚ := (u.1 : ℚ) / u.2

theorem ratMass_rescale (u : Weight) (d n : ℕ) :
    ratMass (u.1, u.2 * (d * n)) = (ratMass u / d) / n := by
  simp only [ratMass, Nat.cast_mul, div_div, mul_assoc]

local instance rowDecEq (p : List ℕ) : DecidableEq (HaltingLCS.LocalWord.LRow
    (HaltingLCS.LocalWord.Names p) (HaltingLCS.LocalWord.supportedWord p).length) :=
  by
    open HaltingLCS.LocalWord in
    let _ : DecidableEq (Names p) := inferInstanceAs (DecidableEq {i : ℕ // i ∈ p.toFinset})
    let _ : DecidableEq (HaltingLCS.LocalWord.ConjIdx (HaltingLCS.LocalWord.Names p)
        (HaltingLCS.LocalWord.supportedWord p).length) :=
      inferInstanceAs (DecidableEq (HaltingLCS.LocalWord.Names p ⊕
        ((HaltingLCS.LocalWord.Names p × Bool) ⊕
          (Bool × Fin (HaltingLCS.LocalWord.supportedWord p).length))))
    unfold HaltingLCS.LocalWord.LRow
    infer_instance

theorem template_count (p : List ℕ) :
    (templateRows p).length =
      Fintype.card (HaltingLCS.LocalWord.LRow (HaltingLCS.LocalWord.Names p)
        (HaltingLCS.LocalWord.supportedWord p).length) := by
  simp only [templateRows, List.length_map]
  exact (supportedRows p).length_eq_card

theorem renderWeighted_mem_mass (u : Weight) (s d : ℕ) (w : List ℕ)
    (rows : List (Packet Ref)) (r : NumRow × Weight)
    (hr : r ∈ renderWeighted d rows (s,w,u)) :
    ratMass r.2 = (ratMass u / d) / rows.length := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
  exact ratMass_rescale u d rows.length

theorem render_plain_fibre (L d s : ℕ) (w : List ℕ) (z : Weight)
    (h : w.length ≤ L) :
    runIndexed d (fixedLibrary L) ((wordKeyCap L (equalityPattern w),w,z),s) =
      renderWeighted d (templateRows (equalityPattern w)) (s,w,z) := by
  rw [runIndexed, raw_template_exact L w h]

theorem runTable_map_occurrences (L d : ℕ) (x : PlainWords)
    (h : ∀ y ∈ x, y.1.length ≤ L) :
    runTable d (fixedLibrary L) (x.map (prepareWord L)) =
      x.zipIdx.flatMap (fun y =>
        renderWeighted d (templateRows (equalityPattern y.1.1)) (y.2,y.1.1,y.1.2)) := by
  unfold runTable
  rw [List.zipIdx_map, List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro y hy
  exact render_plain_fibre L d y.2 y.1.1 y.1.2 (h _ (List.fst_mem_of_mem_zipIdx hy))

theorem compilePlain_occurrences (L : ℕ) (x : PlainInput)
    (h : ∀ y ∈ x.1, y.1.length ≤ L) (hs : x.2.length ≤ L) :
    compilePlain L x =
      (x.1.zipIdx.flatMap fun y =>
        renderWeighted 2 (templateRows (equalityPattern y.1.1)) (y.2,y.1.1,y.1.2)) ++
      renderWeighted 4 (templateRows (equalityPattern x.2)) (x.1.length,x.2,(1,1)) ++
      markerWeighted := by
  unfold compilePlain compileBounded preparePlain prepareSpecial
  rw [List.length_map, runTable_map_occurrences L 2 x.1 h, render_plain_fibre L 4 x.1.length x.2 (1,1) hs]

theorem compileSigned_occurrences (L : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L) :
    compileSigned L x =
      ((splitInput x).1.zipIdx.flatMap fun y =>
        renderWeighted 2 (templateRows (equalityPattern y.1.1)) (y.2,y.1.1,y.1.2)) ++
      renderWeighted 4 (templateRows (equalityPattern (specialWord x.2)))
        (x.1.length,specialWord x.2,(1,1)) ++ markerWeighted := by
  have h' (y : List ℕ × Weight) (hy : y ∈ (splitInput x).1) : y.1.length ≤ L := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact (splitWord_length a.1).le.trans (h a ha)
  have hs' : (splitInput x).2.length ≤ L := (specialWord_length x.2).le.trans hs
  simpa only [compileSigned, splitInput, List.length_map] using compilePlain_occurrences L (splitInput x) h' hs'

end HaltingLCS.NativeLocalTemplates
