import NativeCoefficientRows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-! Native binary greedy elimination. Retain the original independent
rows, using reduced pivots only as working memory. This file certifies
runtime and memory; a separate file certifies the mathematical span. -/

namespace HaltingLCS.NativeBinarySelection

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows

abbrev Pivot := ℕ × Row
abbrev Pivots := List Pivot
abbrev State := Pivots × List Row
abbrev Input := ℕ × List Row
def ep : Pivot ↪ List Bool := encPair encUnary encBits
abbrev eP : Pivots ↪ List Bool := encList ep
abbrev eRows : List Row ↪ List Bool := encList encBits
def eState : State ↪ List Bool := encPair eP eRows
def eInput : Input ↪ List Bool := encPair encUnary eRows

def eliminate (r : Row) (p : Pivot) : Row :=
  if r.getD p.1 false then r.zipWith Bool.xor p.2 else r

theorem eliminate_polytime :
    ComputableInPolyTime (fun p : Row × Pivot => eliminate p.1 p.2)
      (encPair encBits ep) encBits := by
  let hr := fst encBits ep
  let hp := snd encBits ep
  exact (bitsGetDWithInput hr hp.fst' false).ite (bitsZipWithInput Bool.xor hr hp.snd') hr

theorem eliminate_length_le (r : Row) (p : Pivot) : (eliminate r p).length ≤ r.length := by
  unfold eliminate
  split <;> simp [List.length_zipWith]

theorem eliminate_length_eq (r : Row) (p : Pivot) (h : p.2.length = r.length) :
    (eliminate r p).length = r.length := by
  unfold eliminate
  split <;> simp [List.length_zipWith, h]

def reduce (ps : Pivots) (r : Row) : Row := ps.foldl eliminate r

theorem reduce_le (ps : Pivots) (r : Row) : (reduce ps r).length ≤ r.length := by
  induction ps generalizing r with
  | nil => exact le_rfl
  | cons p ps ih => exact (ih (eliminate r p)).trans (eliminate_length_le r p)

theorem reduce_eq (ps : Pivots) (r : Row) (h : ∀ p ∈ ps, p.2.length = r.length) :
    (reduce ps r).length = r.length := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    have hh := eliminate_length_eq r p (h p (by simp))
    exact (ih (eliminate r p) (fun q hq => (h q (by simp [hq])).trans hh.symm)).trans hh

theorem reduce_polytime :
    ComputableInPolyTime (fun p : Pivots × Row => reduce p.1 p.2)
      (encPair eP encBits) encBits := by
  refine foldlWith (encA := ep) (encL := eP) (encB := encBits) (encP := encBool)
    (par := fun _ => true) (list := Prod.fst) (step := fun _ r p => eliminate r p)
    (const true) (fst eP encBits) (snd eP encBits)
    (eliminate_polytime.comp ((fst (encPair encBool encBits) ep).snd'.prod
      (snd (encPair encBool encBits) ep)))
    (length_bits_comp (snd eP encBits)).polyBounded ?_
  exact fun p i _ => reduce_le (p.1.take i) p.2

def pivotAt (r : Row) : ℕ := r.idxOf true

theorem pivotAt_polytime :
    ComputableInPolyTime pivotAt encBits encUnary :=
  (idxOfWithInput (encA := encBool) id' (const true)).comp bitsToList

def step (n : ℕ) (st : State) (r : Row) : State :=
  if r.length = n then
    let v := reduce st.1 r
    let j := pivotAt v
    if j < v.length then (st.1 ++ [(j, v)], st.2 ++ [r]) else st
  else st

theorem step_polytime :
    ComputableInPolyTime (fun p : ℕ × State × Row => step p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair eState encBits)) eState := by
  let hn := fst encUnary (encPair eState encBits)
  let hs := (snd encUnary (encPair eState encBits)).fst'
  let hr := (snd encUnary (encPair eState encBits)).snd'
  let hv := reduce_polytime.comp (hs.fst'.prod hr)
  let hj := pivotAt_polytime.comp hv
  have hp : ComputableInPolyTime
      (fun p : ℕ × State × Row => p.2.1.1 ++
        [(pivotAt (reduce p.2.1.1 p.2.2), reduce p.2.1.1 p.2.2)])
      (encPair encUnary (encPair eState encBits)) eP :=
    listAppend' hs.fst' ((hj.prod hv).cons' (const []))
  have hq : ComputableInPolyTime (fun p : ℕ × State × Row => p.2.1.2 ++ [p.2.2])
      (encPair encUnary (encPair eState encBits)) eRows :=
    listAppend' hs.snd' (hr.cons' (const []))
  exact ite_decide (decide_eq' (length_bits_comp hr) hn)
    (ite_decide (unary_lt' hj (length_bits_comp hv)) (hp.prod hq) hs) hs

def scan (n : ℕ) (rs : List Row) : State :=
  rs.foldl (step n) ([], [])

def Bounded (n k : ℕ) (st : State) : Prop :=
  st.1.length ≤ k ∧ st.2.length ≤ k ∧
    (∀ p ∈ st.1, p.1 ≤ n ∧ p.2.length = n) ∧
    ∀ r ∈ st.2, r.length = n

theorem step_bounded {n k : ℕ} {st : State} (h : Bounded n k st) (r : Row) :
    Bounded n (k + 1) (step n st r) := by
  have hmono : Bounded n (k+1) st := ⟨by have := h.1; omega,
    by have := h.2.1; omega, h.2.2⟩
  by_cases hw : r.length = n
  · rw [step, ite_eq_left hw]
    dsimp only
    by_cases hp : pivotAt (reduce st.1 r) < (reduce st.1 r).length
    · rw [ite_eq_left hp]
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hv : (reduce st.1 r).length = n :=
        (reduce_eq _ _ (fun p hm => (h3 p hm).2.trans hw.symm)).trans hw
      refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
      · intro p hp'
        rcases List.mem_append.mp hp' with hm | hm
        · exact h3 p hm
        · rcases List.mem_singleton.mp hm with rfl
          exact ⟨by omega, hv⟩
      · intro q hq
        rcases List.mem_append.mp hq with hm | hm
        · exact h4 q hm
        · rcases List.mem_singleton.mp hm with rfl
          exact hw
    · rwa [ite_eq_right hp]
  · rwa [step, ite_eq_right hw]

theorem scan_bounded (n : ℕ) (rs : List Row) : Bounded n rs.length (scan n rs) := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨by simp [scan], by simp [scan], by simp [scan], by simp [scan]⟩
  | append_singleton rs r ih =>
      simpa only [scan, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_append, List.length_singleton] using step_bounded ih r

private theorem encList_rect_le {A : Type} (enc : A ↪ List Bool) (xs : List A) (w : ℕ)
    (h : ∀ x ∈ xs, (enc x).length ≤ w) :
    (encList enc xs).length ≤ xs.length * (2 * w + 1) := by
  rw [length_encList]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hy := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ht : 2 * (enc x).length + 1 ≤ 2 * w + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 hx) 1
    simpa only [Nat.succ_mul] using (Nat.add_le_add ht hy).trans (by apply le_of_eq; ring)

def stateBudget (p : Input) : ℕ := p.2.length * (14 * p.1 + 7) + 1

theorem state_size {n k : ℕ} {st : State} (h : Bounded n k st) :
    (eState st).length ≤ k * (14 * n + 7) + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp : (eP st.1).length ≤ k * (2 * (3*n+1)+1) := by
    refine (encList_rect_le ep st.1 _ ?_).trans (Nat.mul_le_mul_right _ h1)
    intro q hq
    have he := h3 q hq
    simp only [ep, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    omega
  have hr : (eRows st.2).length ≤ k * (2*n+1) := by
    refine (encList_rect_le encBits st.2 n ?_).trans (Nat.mul_le_mul_right _ h2)
    intro r hm
    simp only [encBits_apply, h4 r hm, le_rfl]
  simp only [eState, length_encPair]
  rw [Nat.mul_add k  (14 * n) 7]
  calc
    _ ≤ 2 * (k * (2 * (3 * n + 1) + 1)) + 1 + k * (2 * n + 1) := by omega
    _ = k * (14 * n) + k * 7 + 1 := by ring

theorem stateBudget_polytime : ComputableInPolyTime stateBudget eInput encUnary := by
  have hd := fst encUnary eRows
  have ht := (length_list encBits).comp (snd encUnary eRows)
  exact unary_add' (unary_mul' ht (unary_add' (unary_mul' (const 14) hd) (const 7))) (const 1)

theorem scan_polytime :
    ComputableInPolyTime (fun p : Input => scan p.1 p.2) eInput eState := by
  refine foldlWith (encA := encBits) (encL := eRows) (encB := eState) (encP := encUnary)
    (par := Prod.fst) (list := Prod.snd) (step := step) (fst encUnary eRows) (snd encUnary eRows)
    (const ([], [])) ?_ stateBudget_polytime.polyBounded ?_
  · exact step_polytime.comp
      ((fst (encPair encUnary eState) encBits).fst'.prod
        ((fst (encPair encUnary eState) encBits).snd'.prod (snd (encPair encUnary eState) encBits)))
  · intro p i _
    exact (state_size (scan_bounded p.1 (p.2.take i))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (List.length_take_le' _ _)) _)

def output (p : Input) : ℕ × ℕ × Array Row :=
  let rs := (scan p.1 p.2).2
  (p.1, rs.length, rs.toArray)

def encOutputSelection : (ℕ × ℕ × Array Row) ↪ List Bool :=
  encPair encUnary (encPair encUnary (arrayEnc encBits))

theorem output_polytime : ComputableInPolyTime output eInput encOutputSelection := by
  have h := scan_polytime.snd'
  exact (fst encUnary eRows).prod (((length_list encBits).comp h).prod
    ((toArray_polytime encBits).comp h))

theorem output_dimensions (p : Input) :
    (output p).2.2.size = (output p).2.1 ∧ (output p).2.1 ≤ p.2.length ∧
    ∀ r ∈ (output p).2.2.toList, r.length = (output p).1 := by
  have h := scan_bounded p.1 p.2
  exact ⟨by simp [output], h.2.1, h.2.2.2⟩

end HaltingLCS.NativeBinarySelection

#print axioms HaltingLCS.NativeBinarySelection.output_polytime
#print axioms HaltingLCS.NativeBinarySelection.output_dimensions
