module

public import Papers.LowTotalDegree.TupleVerifierRemainder
import Mathlib.Tactic

/-! An executable search over binary monic polynomial coefficients, using
the materialized coefficient-vector remainder from TupleVerifierRemainder. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Polynomial

/-- Every binary tail, enumerated exactly once by successive concatenation. -/
def binaryTailVectors : (n : ℕ) → List (Vector (ZMod 2) n)
  | 0 => [Vector.ofFn Fin.elim0]
  | n + 1 => (binaryTailVectors n).map (fun v => v.push 0) ++
      (binaryTailVectors n).map (fun v => v.push 1)

theorem binaryTailVectors_length (n : ℕ) : (binaryTailVectors n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binaryTailVectors, ih, pow_succ, mul_two]

theorem binaryTailVectors_complete (n : ℕ) (v : Vector (ZMod 2) n) : v ∈ binaryTailVectors n := by
  induction n with
  | zero =>
    have hv : v = Vector.ofFn Fin.elim0 := by
      apply Vector.ext
      intro i hi
      omega
    simp [binaryTailVectors, hv]
  | succ n ih =>
    have hback : v.back = 0 ∨ v.back = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) v.back
    have hp := Vector.push_pop_back v
    have hv := ih v.pop
    rcases hback with h | h
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨v.pop, hv, by rwa [← h]⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨v.pop, hv, by rwa [← h]⟩)

private theorem get_last_push_one {n : ℕ} (v : Vector (ZMod 2) n) :
    (v.push 1).get (Fin.last n) = 1 := by
  change (v.push 1)[n] = 1
  exact Vector.getElem_push_eq

private theorem get_castSucc_push_one {n : ℕ} (v : Vector (ZMod 2) n) (i : Fin n) :
    (v.push 1).get i.castSucc = v.get i := by
  change (v.push 1)[i.val] = v[i.val]
  exact Vector.getElem_push_lt i.isLt

theorem polynomialFromWire_push_one {n : ℕ} (v : Vector (ZMod 2) n) :
    polynomialFromWire (v.push 1).get = monicBinaryCandidate v.get := by
  unfold polynomialFromWire monicBinaryCandidate
  rw [Fin.sum_univ_castSucc, add_comm, get_last_push_one, map_one, one_mul]
  simp only [Fin.val_last, Fin.val_castSucc, get_castSucc_push_one]

private theorem monicWire_data {n : ℕ} (v : Vector (ZMod 2) (n + 1))
    (hv : v.get (Fin.last n) = 1) :
    (polynomialFromWire v.get).Monic ∧ (polynomialFromWire v.get).degree = n := by
  have hc : (polynomialFromWire v.get).coeff n = 1 := by
    rw [polynomialFromWire_coeff, wireCoeff, dite_eq_left (Nat.lt_succ_self n)]
    exact hv
  have hd : (polynomialFromWire v.get).degree = n := le_antisymm
    (degree_le_of_natDegree_le (polynomialFromWire_degree _))
    (le_degree_of_ne_zero (by simp [hc]))
  refine ⟨?_, hd⟩
  have hn := natDegree_eq_of_degree_eq_some hd
  change (polynomialFromWire v.get).leadingCoeff = 1
  rwa [← coeff_natDegree, hn]

/-- The exact remainder test for a supplied monic candidate. -/
def checkBinaryModulus (k : ℕ) (v : Vector (ZMod 2) (k + 1)) : Bool :=
  (List.finRange (k / 2 + 1)).all (fun e =>
    if e.val = 0 then true else
      (binaryTailVectors e.val).all (fun q =>
        !vectorMonicDivides (q.push 1).get (by have := e.isLt; omega) v))

theorem checkBinaryModulus_exact {k : ℕ} (hk : 0 < k) (v : Vector (ZMod 2) (k + 1))
    (hv : v.get (Fin.last k) = 1) :
    checkBinaryModulus k v = true ↔ Irreducible (polynomialFromWire v.get) := by
  classical
  obtain ⟨hm, hd⟩ := monicWire_data v hv
  have hd' := natDegree_eq_of_degree_eq_some hd
  have hn : polynomialFromWire v.get ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hd'
    omega
  rw [verifierField_trial_remainder_iff hm hn, hd', checkBinaryModulus, List.all_eq_true]
  constructor
  · intro h q hq hdeg
    have hq0 : 0 < q.natDegree := (mem_Ioc.mp hdeg).1
    have hqL : q.natDegree < k / 2 + 1 := by have := (mem_Ioc.mp hdeg).2; omega
    let e : Fin (k / 2 + 1) := ⟨q.natDegree, hqL⟩
    let tail : Vector (ZMod 2) q.natDegree := Vector.ofFn (fun j => q.coeff j.val)
    have hh := h e (List.mem_finRange e)
    have he0 : e.val ≠ 0 := hq0.ne'
    rw [ite_eq_right he0, List.all_eq_true] at hh
    have htest := hh tail (binaryTailVectors_complete _ _)
    have hqv : polynomialFromWire (tail.push 1).get = q := by
      rw [polynomialFromWire_push_one]
      have ht : tail.get = fun j : Fin q.natDegree => q.coeff j.val := by
        funext j
        change (Vector.ofFn (fun j : Fin q.natDegree => q.coeff j.val))[j.val] = _
        exact Vector.getElem_ofFn j.isLt
      rw [ht]
      exact monicBinaryCandidate_surjective hq
    have hLead : (tail.push 1).get (Fin.last q.natDegree) = 1 := get_last_push_one _
    have he := vectorMonicDivides_exact (tail.push 1).get (by omega) hLead v
      (hqv.symm ▸ hq) (by rw [hqv]; exact degree_eq_natDegree hq.ne_zero)
    rw [hqv] at he
    intro hz
    have hdvd := (modByMonic_eq_zero_iff_dvd hq).mp hz
    rw [he.mpr hdvd] at htest
    contradiction
  · intro h e _
    by_cases he : e.val = 0
    · exact ite_eq_left he
    · rw [ite_eq_right he, List.all_eq_true]
      intro tail _
      have hLead : (tail.push (1 : ZMod 2)).get (Fin.last e.val) = 1 := get_last_push_one _
      obtain ⟨hmq, hdq⟩ := monicWire_data (tail.push (1 : ZMod 2)) hLead
      have hdq' := natDegree_eq_of_degree_eq_some hdq
      have he' : e.val ≤ k + 1 := by have := e.isLt; omega
      have htest := vectorMonicDivides_exact (tail.push 1).get he' hLead v hmq hdq
      have hmem : (polynomialFromWire (tail.push 1).get).natDegree ∈ Finset.Ioc 0 (k / 2) := by
        rw [hdq', mem_Ioc]
        omega
      cases hh : vectorMonicDivides (tail.push 1).get he' v with
      | false => rfl
      | true =>
        exact False.elim (h _ hmq hmem ((modByMonic_eq_zero_iff_dvd hmq).mpr (htest.mp hh)))

/-- Construct an irreducible modulus simply by searching the finite binary
tails; no classical choice is executed. -/
def searchBinaryModulus (k : ℕ) : Option (Vector (ZMod 2) (k + 1)) :=
  ((binaryTailVectors k).map (fun v => v.push 1)).find? (checkBinaryModulus k)

theorem searchBinaryModulus_sound {k : ℕ} (hk : 0 < k)
    {v : Vector (ZMod 2) (k + 1)} (h : searchBinaryModulus k = some v) :
    (polynomialFromWire v.get).Monic ∧ Irreducible (polynomialFromWire v.get) ∧
      (polynomialFromWire v.get).natDegree = k := by
  have hM := List.mem_of_find?_eq_some h
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hM
  have hv : (w.push (1 : ZMod 2)).get (Fin.last k) = 1 := get_last_push_one _
  obtain ⟨hm, hd⟩ := monicWire_data _ hv
  exact ⟨hm, (checkBinaryModulus_exact hk _ hv).mp (List.find?_some h),
    natDegree_eq_of_degree_eq_some hd⟩

/-- The executable search always succeeds at the field exponent used by the
answer-reduction verifier. -/
theorem searchBinaryModulus_complete (h s : ℕ) :
    ∃ v, searchBinaryModulus (fieldExponent h s) = some v := by
  let k := fieldExponent h s
  obtain ⟨p, hm, hi, hd⟩ := verifierField_has_modulus h s
  cases hh : searchBinaryModulus k with
  | some v => exact ⟨v, rfl⟩
  | none =>
    let w : Vector (ZMod 2) k := Vector.ofFn fun j => p.coeff j
    have hw : (w.push (1 : ZMod 2)).get (Fin.last k) = 1 := get_last_push_one _
    have hP : polynomialFromWire (w.push 1).get = p := by
      rw [polynomialFromWire_push_one]
      have he : w.get = fun j : Fin k => p.coeff j := by
        funext j
        change (Vector.ofFn (fun j : Fin k => p.coeff j.val))[j.val] = _
        exact Vector.getElem_ofFn j.isLt
      rw [he]
      subst k
      rw [← hd]
      exact monicBinaryCandidate_surjective hm
    have hmem : w.push 1 ∈ (binaryTailVectors k).map (fun v => v.push 1) :=
      List.mem_map.mpr ⟨w, binaryTailVectors_complete k w, rfl⟩
    have hn := (List.find?_eq_none.mp hh) _ hmem
    have hr := (checkBinaryModulus_exact (fieldExponent_pos h s) _ hw).mpr (hP.symm ▸ hi)
    exact (hn hr).elim

end Papers.LowTotalDegree.Tuple
