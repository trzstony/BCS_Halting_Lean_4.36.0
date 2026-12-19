module

public import Papers.LowTotalDegree.TupleRawCircuit
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Address-order bridge for the decoupled 5SAT source format. The source
describer indexes truth tables with natural-number addresses, read least
significant bit first. The tuple verifier uses Boolean functions on the
address positions. The two clause predicates agree with this exact coding. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset

def sourceAddressBits (m : ℕ) (i : Fin (2 ^ m)) : Fin m → Bool :=
  fun j => i.val.testBit j.val

theorem sourceAddressBits_injective (m : ℕ) : Function.Injective (sourceAddressBits m) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · exact congrFun h ⟨k, hk⟩
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk)
    exact (Nat.testBit_lt_two_pow (i.isLt.trans_le hp)).trans
      (Nat.testBit_lt_two_pow (j.isLt.trans_le hp)).symm

noncomputable def sourceAddressEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  Equiv.ofBijective (sourceAddressBits m) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sourceAddressBits_injective m, by simp⟩)

@[simp] theorem sourceAddressEquiv_apply (m : ℕ) (i : Fin (2 ^ m)) :
    sourceAddressEquiv m i = sourceAddressBits m i := rfl

/-- The five numeric addresses in order, then the five literal signs. -/
def sourceIndexedClause (m : Fin 5 → ℕ) (a : (i : Fin 5) → Fin (2 ^ m i))
    (o : Fin 5 → Bool) : Fin (clauseInputCount m) → Bool :=
  Fin.addCases (fun j =>
    let r := (finSigmaFinEquiv (n := m)).symm j
    sourceAddressBits (m r.1) (a r.1) r.2) o

@[simp] theorem sourceIndexedClause_address (m : Fin 5 → ℕ)
    (a : (i : Fin 5) → Fin (2 ^ m i)) (o : Fin 5 → Bool) (i : Fin 5) (j : Fin (m i)) :
    sourceIndexedClause m a o (Fin.castAdd 5 (finSigmaFinEquiv ⟨i, j⟩)) =
      sourceAddressBits (m i) (a i) j := by
  simp only [sourceIndexedClause, Fin.addCases_left]
  exact congrArg (fun r : Σ i : Fin 5, Fin (m i) => sourceAddressBits (m r.1) (a r.1) r.2)
    ((finSigmaFinEquiv (n := m)).symm_apply_apply ⟨i, j⟩)

@[simp] theorem sourceIndexedClause_sign (m : Fin 5 → ℕ)
    (a : (i : Fin 5) → Fin (2 ^ m i)) (o : Fin 5 → Bool) (i : Fin 5) :
    sourceIndexedClause m a o (Fin.natAdd (∑ j, m j) i) = o i := by
  exact Fin.addCases_right i

/-- Repackage any Boolean circuit input exactly as a clause. Thus the source
gate check imposes no extra conditions on the bits in a clause input. -/
theorem sourceIndexedClause_surjective (m : Fin 5 → ℕ)
    (x : Fin (clauseInputCount m) → Bool) :
    ∃ (a : (i : Fin 5) → Fin (2 ^ m i)) (o : Fin 5 → Bool), sourceIndexedClause m a o = x := by
  let a (i : Fin 5) := (sourceAddressEquiv (m i)).symm
    (fun j => x (Fin.castAdd 5 (finSigmaFinEquiv ⟨i, j⟩)))
  let o (i : Fin 5) := x (Fin.natAdd (∑ j, m j) i)
  refine ⟨a, o, funext fun j => ?_⟩
  refine Fin.addCases (motive := fun j => sourceIndexedClause m a o j = x j) ?_ ?_ j
  · intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := (finSigmaFinEquiv (n := m)).surjective k
    rw [sourceIndexedClause_address, ← sourceAddressEquiv_apply]
    exact congrFun ((sourceAddressEquiv (m i)).apply_symm_apply _) j
  · intro i
    exact sourceIndexedClause_sign m a o i

/-- Pull back numerical tables to the exact tuple address coordinates. -/
noncomputable def pullSourceTables (m : Fin 5 → ℕ)
    (w : (i : Fin 5) → Fin (2 ^ m i) → Bool) (i : Fin 5)
    (address : Fin (m i) → Bool) : Bool :=
  w i ((sourceAddressEquiv (m i)).symm address)

theorem sourceCircuitSatisfies_indexed_iff {s : ℕ} (m : Fin 5 → ℕ)
    (C : OrderedCircuit (clauseInputCount m) s)
    (w : (i : Fin 5) → Fin (2 ^ m i) → Bool) :
    sourceCircuitSatisfies m C (pullSourceTables m w) ↔
      ∀ (a : (i : Fin 5) → Fin (2 ^ m i)) (o : Fin 5 → Bool),
        C.eval (sourceIndexedClause m a o) = true → ∃ i, w i (a i) = o i := by
  constructor
  · intro h a o ho
    have hh := h _ ho
    simpa only [pullSourceTables, sourceIndexedClause_address, sourceIndexedClause_sign,
      ← sourceAddressEquiv_apply, Equiv.symm_apply_apply] using hh
  · intro h x hx
    obtain ⟨a, o, rfl⟩ := sourceIndexedClause_surjective m x
    simpa only [pullSourceTables, sourceIndexedClause_address, sourceIndexedClause_sign,
      ← sourceAddressEquiv_apply, Equiv.symm_apply_apply] using h a o hx

/-- The raw padded source circuit in its native indexed clause format has
the same satisfying assignments as the verifier's actual gate-check. -/
theorem raw_lowered_satisfies_indexed_iff {s : ℕ} (m : Fin 5 → ℕ) (hs : 0 < s)
    (gs : List RawClauseGate) (hg : RawClauseGate.ValidList gs (clauseInputCount m))
    (hn : 0 < gs.length) (hl : gs.length ≤ s) (w : (i : Fin 5) → Fin (2 ^ m i) → Bool) :
    (canonicalFiveLayout m s).satisfies
      ((RawClauseGate.compile gs (clauseInputCount m) s hs).toCheck
        (by unfold clauseInputCount; omega)) (pullSourceTables m w) ↔
    ∀ (a : (i : Fin 5) → Fin (2 ^ m i)) (o : Fin 5 → Bool),
      RawClauseGate.evalList gs
        (fun i => if hi : i < clauseInputCount m then sourceIndexedClause m a o ⟨i, hi⟩
          else false) = true → ∃ i, w i (a i) = o i := by
  rw [lowered_satisfies_iff, sourceCircuitSatisfies_indexed_iff]
  simp only [RawClauseGate.compile_output_exact hs gs hg hn hl]

end Papers.LowTotalDegree.Tuple
