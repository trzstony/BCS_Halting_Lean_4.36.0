module

public import Papers.LowTotalDegree.TupleNativeSourceTreeWire
import Mathlib.Tactic

/-! Read a list encoded as a spine of binary pairs, retaining exact raw subtree packets.
Each iteration removes the first pair and its head; framed storage of that head costs no more
than the removed input storage, even on a malformed packet. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

abbrev SourceTreeListState := Option (List Bool × List (List Bool))

def sourceTreeListStateEncoding : SourceTreeListState ↪ List Bool :=
  encOption (encPair encBits (encList encBits))

def nativeSourceTreeListStep (st : SourceTreeListState) : SourceTreeListState :=
  st.elim none fun p =>
    if p.1 = [false] then st
    else (nativeSourceTreePair p.1).map (fun q => (q.2,q.1 :: p.2))

private theorem nativeSourceTreeListStep_polytime :
    ComputableInPolyTime nativeSourceTreeListStep sourceTreeListStateEncoding
      sourceTreeListStateEncoding := by
  let enc := encPair encBits (encList encBits)
  have hfirst : ComputableInPolyTime (fun q : SourceTreeListState × (List Bool × List (List Bool))
      => q.2.1) (encPair (encOption enc) enc) encBits := by unfold enc; fun_prop
  have hmap : ComputableInPolyTime
      (fun q : (SourceTreeListState × (List Bool × List (List Bool))) × (List Bool × List Bool) =>
        (q.2.2,q.2.1 :: q.1.2.2)) (encPair (encPair (encOption enc) enc) (encPair encBits encBits))
        enc := by unfold enc; fun_prop
  have hstep := (nativeSourceTreePair_polytime.comp hfirst).optionMapWithInput
    (f := fun p q => (q.2, q.1 :: p.2.2)) hmap
  change ComputableInPolyTime nativeSourceTreeListStep (encOption enc) (encOption enc)
  unfold nativeSourceTreeListStep
  refine (ComputableInPolyTime.id' (encIn := encOption enc)).optionElimWithInput (.const none) ?_
  apply ((hfirst.beq (.const [false])).ite (ComputableInPolyTime.fst _ _) hstep).of_enc_eq
  intro q
  simp only [Function.comp_apply, beq_iff_eq]

private theorem nativeSourceTreePair_lengths {w l r : List Bool}
    (h : nativeSourceTreePair w = some (l, r)) : 1 + l.length + r.length ≤ w.length := by
  cases w with
  | nil => simp [nativeSourceTreePair] at h
  | cons b tail =>
      cases b with
      | false => simp [nativeSourceTreePair] at h
      | true =>
          change nativeSourceTreeSplit tail = some (l,r) at h
          cases hcut : nativeSourceTreeEnd tail with
          | none => simp only [nativeSourceTreeSplit,hcut,Option.map_none,reduceCtorEq] at h
          | some i =>
              simp only [nativeSourceTreeSplit,hcut,Option.map_some,Option.some.injEq,
                Prod.mk.injEq] at h
              rw [← h.1, ← h.2, List.length_cons, List.length_take, List.length_drop]
              omega

private theorem nativeSourceTreeListStep_growth (st : SourceTreeListState) :
    (sourceTreeListStateEncoding (nativeSourceTreeListStep st)).length ≤
      (sourceTreeListStateEncoding st).length := by
  rcases st with _ | ⟨w, a⟩
  · rfl
  change (sourceTreeListStateEncoding
    (if w = [false] then some (w,a) else
      (nativeSourceTreePair w).map (fun q => (q.2,q.1 :: a)))).length ≤ _
  split
  · exact Nat.le_refl _
  · cases h : nativeSourceTreePair w with
    | none => exact Nat.zero_le _
    | some pair =>
        rcases pair with ⟨l,r⟩
        have hs := nativeSourceTreePair_lengths h
        simp only [Option.map_some, sourceTreeListStateEncoding, encOption_some,
          List.length_cons, length_encPair, encBits_apply, encList_cons, List.length_append,
          length_frame]
        omega

def nativeSourceTreeListStart (w : List Bool) : SourceTreeListState := some (w,[])

def nativeSourceTreeListFinish (st : SourceTreeListState) : Option (List (List Bool)) :=
  st.elim none (fun p => if p.1 = [false] then some p.2.reverse else none)

def nativeSourceTreeList (w : List Bool) : Option (List (List Bool)) :=
  nativeSourceTreeListFinish (nativeSourceTreeListStep^[w.length] (nativeSourceTreeListStart w))

theorem nativeSourceTreeList_polytime :
    ComputableInPolyTime nativeSourceTreeList encBits (encOption (encList encBits)) := by
  have hstart : ComputableInPolyTime nativeSourceTreeListStart encBits
      sourceTreeListStateEncoding := by
    unfold nativeSourceTreeListStart sourceTreeListStateEncoding
    fun_prop
  have hloop := ComputableInPolyTime.iterate_of_bounded_growth
    (count := List.length) (by fun_prop) hstart nativeSourceTreeListStep_polytime (growth := 0)
      (fun st => by simpa only [Nat.add_zero] using nativeSourceTreeListStep_growth st)
  let enc := encPair encBits (encList encBits)
  have hfirst : ComputableInPolyTime (fun q : SourceTreeListState × (List Bool × List (List Bool))
      => q.2.1) (encPair (encOption enc) enc) encBits := by unfold enc; fun_prop
  have hf : ComputableInPolyTime (fun q : SourceTreeListState × (List Bool × List (List Bool))
      => some q.2.2.reverse) (encPair (encOption enc) enc) (encOption (encList encBits)) := by
    unfold enc
    fun_prop
  have hfinish : ComputableInPolyTime nativeSourceTreeListFinish sourceTreeListStateEncoding
      (encOption (encList encBits)) := by
    unfold nativeSourceTreeListFinish
    refine (ComputableInPolyTime.id' (encIn := encOption enc)).optionElimWithInput (.const none) ?_
    apply ((hfirst.beq (.const [false])).ite hf (.const none)).of_enc_eq
    intro q
    simp only [beq_iff_eq]
  exact hfinish.comp hloop

def sourceTreeListWire : List (List Bool) → List Bool
  | [] => [false]
  | w :: ws => true :: (w ++ sourceTreeListWire ws)

private theorem sourceTreeListWire_length (ws : List (List Bool)) :
    ws.length ≤ (sourceTreeListWire ws).length := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons w ws ih => simp only [sourceTreeListWire, List.length_cons, List.length_append]; omega

private theorem nativeSourceTreeListIterate_exact (ws acc : List (List Bool))
    (h : ∀ w ∈ ws, SourceTreeWord w) (n : ℕ) (hn : ws.length ≤ n) :
    nativeSourceTreeListStep^[n] (some (sourceTreeListWire ws,acc)) =
      some ([false],ws.reverse ++ acc) := by
  induction n generalizing ws acc with
  | zero =>
      have hz : ws.length = 0 := by omega
      have hw : ws = [] := List.length_eq_zero_iff.mp hz
      subst ws
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      cases ws with
      | nil =>
          simp only [sourceTreeListWire, nativeSourceTreeListStep, Option.elim_some, ite_true]
          have hnil := ih [] acc (by simp) (Nat.zero_le n)
          exact hnil
      | cons w ws =>
          have hw := h w (List.mem_cons_self)
          have hs : ∀ x ∈ ws, SourceTreeWord x := fun x hx => h x (List.mem_cons_of_mem w hx)
          have hn' : ws.length ≤ n := by simpa only [List.length_cons, Nat.succ_le_succ_iff]
            using hn
          simp only [sourceTreeListWire, nativeSourceTreeListStep, Option.elim_some,
            List.cons.injEq, Bool.true_eq_false, false_and, ite_false,
            nativeSourceTreePair_exact hw, Option.map_some]
          rw [ih ws (w :: acc) hs hn', List.reverse_cons, List.append_assoc]
          rfl

theorem nativeSourceTreeList_exact (ws : List (List Bool))
    (h : ∀ w ∈ ws, SourceTreeWord w) : nativeSourceTreeList (sourceTreeListWire ws) = some ws := by
  unfold nativeSourceTreeList nativeSourceTreeListStart
  rw [nativeSourceTreeListIterate_exact ws [] h _ (sourceTreeListWire_length ws)]
  simp only [nativeSourceTreeListFinish, Option.elim_some, ite_true, List.append_nil,
    List.reverse_reverse]

end Papers.LowTotalDegree.Tuple
